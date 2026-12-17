-- Prove2me | solution 1 for Young.Hybrid.tsum_factored_rpow
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:59:46.90781+00:00
-- url     : https://prove2.me/submissions/5250351f-c31a-4942-9886-6f90cfdb6b5b

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_ae.hex_c4.Def_Young_Hybrid_SepTools
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_ad.hex_89.Thm_Young_Hybrid_eulerFac_inv_hasSum
import Mathlib

/-!
# Tools for separating the dual factor (Theorem 1.5, stage E2)

* `eulerFac_inv_eq_tsum`: `E(w)⁻¹ = Σ_{m ∈ ⟨pf M⟩} χ*(m) m^{-w}` (`Re w > 0`), the `d`-expansion of
  the reciprocal Euler factors, by Mathlib's finite Euler product over `factoredNumbers`.
* `tsum_factored_rpow`: `Σ_{m ∈ ⟨s⟩} m^{-σ} = ∏_{p ∈ s} (1 - p^{-σ})⁻¹`.
-/

open Complex Finset

namespace Young.Hybrid











end Young.Hybrid



open Complex Finset
open Young
open Young.Hybrid

/-- **`Σ_{m ∈ ⟨s⟩} m^{-σ} = ∏_{p ∈ s} (1 - p^{-σ})⁻¹`.** -/
theorem solution (M : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun m : Nat.factoredNumbers M.primeFactors ↦ ((m : ℕ) : ℝ) ^ (-σ)) ∧
      ∑' m : Nat.factoredNumbers M.primeFactors, ((m : ℕ) : ℝ) ^ (-σ) =
        ∏ p ∈ M.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  have h := eulerFac_inv_hasSum M (1 : DirichletCharacter ℂ 1) (w := (σ : ℂ)) (by simpa using hσ)
  have hval : ∀ m : Nat.factoredNumbers M.primeFactors,
      (1 : DirichletCharacter ℂ 1) (m : ℕ) * (((m : ℕ) : ℂ)) ^ (-(σ : ℂ)) =
        ((((m : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    intro m
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, ofReal_cpow (Nat.cast_nonneg _),
      ofReal_natCast]
    push_cast; ring_nf
  have hs : Summable (fun m : Nat.factoredNumbers M.primeFactors ↦ ((m : ℕ) : ℝ) ^ (-σ)) := by
    refine h.1.congr fun m ↦ ?_
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine ⟨hs, ?_⟩
  have h2 := h.2
  simp only [hval] at h2
  have h3 : HasSum (fun m : Nat.factoredNumbers M.primeFactors ↦ ((m : ℕ) : ℝ) ^ (-σ))
      ((eulerFac M (1 : DirichletCharacter ℂ 1) σ)⁻¹).re := by
    have := (Complex.hasSum_re h2)
    simpa using this
  rw [h3.tsum_eq]
  unfold eulerFac
  rw [← prod_inv_distrib]
  have hf : ∀ p ∈ M.primeFactors, (1 - (1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (-(σ : ℂ)))⁻¹ =
      (((1 - (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
    intro p _
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, ofReal_inv, ofReal_sub, ofReal_one,
      ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast]
    push_cast; ring_nf
  rw [prod_congr rfl hf, ← ofReal_prod, ofReal_re]
