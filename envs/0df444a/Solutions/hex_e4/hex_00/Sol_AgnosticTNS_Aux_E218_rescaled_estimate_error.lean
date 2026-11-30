-- Prove2me | solution 1 for AgnosticTNS.Aux.E218.rescaled_estimate_error
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:14:45.287194+00:00
-- url     : https://prove2.me/submissions/37aaf9af-4832-4f6d-a4e0-50e915ce58ad

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.Aux.E218pf

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma tn_psd {X : Matrix ι ι ℂ} (hX : X.PosSemidef) : WildeQIT.traceNorm X = X.trace.re := by
  open scoped MatrixOrder in
  unfold WildeQIT.traceNorm
  rw [hX.1.eq, CFC.sqrt_mul_self X hX.nonneg]

lemma tn_add_le (X Y : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (X + Y) ≤ WildeQIT.traceNorm X + WildeQIT.traceNorm Y := by
  obtain ⟨U, hU, he⟩ := (BenyOreshkov.AQEC.traceNorm_dual (X + Y)).1.1
  have hX := (BenyOreshkov.AQEC.traceNorm_dual X).1.2 ⟨U, hU, rfl⟩
  have hY := (BenyOreshkov.AQEC.traceNorm_dual Y).1.2 ⟨U, hU, rfl⟩
  rw [he, add_mul, trace_add]
  exact (norm_add_le _ _).trans (add_le_add hX hY)

lemma tn_smul_le (c : ℂ) (X : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (c • X) ≤ ‖c‖ * WildeQIT.traceNorm X := by
  obtain ⟨U, hU, he⟩ := (BenyOreshkov.AQEC.traceNorm_dual (c • X)).1.1
  have hX := (BenyOreshkov.AQEC.traceNorm_dual X).1.2 ⟨U, hU, rfl⟩
  rw [he, smul_mul_assoc, trace_smul, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left hX (norm_nonneg _)

lemma tn_nonneg (X : Matrix ι ι ℂ) : 0 ≤ WildeQIT.traceNorm X :=
  (norm_nonneg _).trans ((BenyOreshkov.AQEC.traceNorm_dual X).1.2 ⟨1, one_mem _, rfl⟩)

end AgnosticTNS.Aux.E218pf

open AgnosticTNS.Aux.E218pf in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (ρ ρh : Matrix ι ι ℂ)
    (hρ : ρ.PosSemidef) (htr : ρ.trace.re = 1) (hρh : ρh.PosSemidef) (htrh : ρh.trace.re = 1)
    (μ μh μu η : ℝ) (hμ0 : 0 ≤ μ) (hμu : μ ≤ μu) :
    (μu ≤ η → WildeQIT.traceNorm ((μ : ℂ) • ρ - 0) ≤ η) ∧
    (0 < μu → WildeQIT.traceNorm (ρ - ρh) ≤ η / (2 * μu) → |μ - μh| ≤ η / 2 →
      WildeQIT.traceNorm ((μ : ℂ) • ρ - (μh : ℂ) • ρh) ≤ η) := by
  constructor
  · intro h
    rw [sub_zero]
    have hpsd : ((μ : ℂ) • ρ).PosSemidef := hρ.smul (by exact_mod_cast hμ0)
    rw [tn_psd hpsd, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, htr]
    linarith
  · intro hμu0 h1 h2
    have e : (μ : ℂ) • ρ - (μh : ℂ) • ρh = (μ : ℂ) • (ρ - ρh) + ((μ - μh : ℝ) : ℂ) • ρh := by
      push_cast; rw [smul_sub, sub_smul]; abel
    rw [e]
    have a1 := tn_smul_le (μ : ℂ) (ρ - ρh)
    have a2 := tn_smul_le ((μ - μh : ℝ) : ℂ) ρh
    rw [tn_psd hρh, htrh, Complex.norm_real, Real.norm_eq_abs, mul_one] at a2
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hμ0] at a1
    have a3 : μ * WildeQIT.traceNorm (ρ - ρh) ≤ η / 2 := by
      calc μ * WildeQIT.traceNorm (ρ - ρh) ≤ μu * (η / (2 * μu)) :=
            mul_le_mul hμu h1 (tn_nonneg _) hμu0.le
        _ = η / 2 := by field_simp
    exact (tn_add_le _ _).trans (by linarith)
