-- Prove2me | solution 1 for NoLowDegTest.theorem_3_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:07:48.592346+00:00
-- url     : https://prove2.me/submissions/d60a4162-b3ae-404c-98a4-68f747dbdd31
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar
import Theorems.hex_43.hex_bd.Thm_NoLowDegTest_lemma_3_9
import Theorems.hex_f1.hex_94.Thm_NoLowDegTest_lemma_3_13
import Theorems.hex_4d.hex_09.Thm_NoLowDegTest_corollary_3_8

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace T35

lemma phase_flat {n q : ℕ} (c : Fin n → ZMod q) :
    phaseState c = flatState (fun j => 2 * Real.pi * ((c j).val : ℝ) / (q : ℝ)) := by
  funext j
  simp only [phaseState, flatState, omegaPow, Fintype.card_fin]
  congr 1
  congr 1
  push_cast
  ring

lemma sub_flat {n q : ℕ} (ε : ℝ) (C : Submodule (ZMod q) (Fin n → ZMod q)) :
    {ψ : Fin n → ℂ | ∃ φ ∈ PC C, 1 - ε ≤ ‖braket ψ φ‖ ^ 2} ⊆
      {ψ | ∃ θ : Fin n → ℝ, 1 - ε ≤ ‖braket ψ (flatState θ)‖ ^ 2} := by
  rintro ψ ⟨φ, ⟨c, -, rfl⟩, h⟩
  exact ⟨_, by rw [← phase_flat]; exact h⟩

end T35

/-- Theorem 3.5, arXiv:2608.00265v1, p. 12: let `C ⊆ F_q^n` be a linear code and
`γ = √(1 − p^t_dec(C^⊥)²) + t(t−1)/n`. Fix `ε < 1 − π/4` and `δ > 0`. For all sufficiently large `n`
(a threshold depending on `ε, δ` only), if `γ ≤ 1/3 − δ` then every `ε`-tester for `P_C` requires at
least `t + 1` copies. -/
theorem solution (ε : ℝ) (hε : ε < 1 - Real.pi / 4) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (q : ℕ) [Fact q.Prime] (C : Submodule (ZMod q) (Fin n → ZMod q))
      (t : ℕ),
      Real.sqrt (1 - pDecode t (dualCode C) ^ 2) + (t : ℝ) * ((t : ℝ) - 1) / (n : ℝ) ≤ 1 / 3 - δ →
      ∀ (k : ℕ) (M : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ), IsTester (PC C) ε k M →
        t + 1 ≤ k := by
  obtain ⟨c, hc, N0, hN0⟩ := lemma_3_13 ε hε
  set N1 : ℕ := ⌈Real.log (4 / (3 * δ)) / c⌉₊ + 1 with hN1
  refine ⟨max N0 N1, fun n hn q _ C t hγ k M hM => ?_⟩
  have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N1 ≤ n := le_trans (le_max_right _ _) hn
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set γ := Real.sqrt (1 - pDecode t (dualCode C) ^ 2) + (t : ℝ) * ((t : ℝ) - 1) / (n : ℝ) with hγdef
  have h38 : traceNorm (rho C t - rhoHaar (Fin n) t) / 2 ≤ γ := by
    have := corollary_3_8 C t
    rw [Fintype.card_fin] at this
    exact this
  apply lemma_3_9 C t γ ε h38 _ k M hM
  -- the Haar mass bound
  have hexp : 2 * Real.exp (-(c * n)) < 3 * δ / 2 := by
    have h1 : Real.log (4 / (3 * δ)) / c < n := by
      have := Nat.le_ceil (Real.log (4 / (3 * δ)) / c)
      have h2 : ((⌈Real.log (4 / (3 * δ)) / c⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn1
      push_cast at h2
      linarith
    have h3 : Real.log (4 / (3 * δ)) < c * n := by
      rw [div_lt_iff₀ hc] at h1; linarith
    have h4 : Real.exp (-(c * n)) < 3 * δ / 4 := by
      have h5 : Real.exp (-(c * n)) < Real.exp (-Real.log (4 / (3 * δ))) := by
        apply Real.exp_lt_exp.2; linarith
      have hpos : (0 : ℝ) < 4 / (3 * δ) := div_pos (by norm_num) (by linarith)
      rw [show Real.exp (-Real.log (4 / (3 * δ))) = 3 * δ / 4 by
        rw [Real.exp_neg, Real.exp_log hpos]; field_simp] at h5
      exact h5
    linarith
  have hmeas : eta (Fin n) ε (PC C) ≤ 2 * Real.exp (-(c * n)) := by
    unfold eta
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    exact le_trans (MeasureTheory.measure_mono (T35.sub_flat ε C)) (hN0 n hn0)
  linarith
