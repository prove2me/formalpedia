-- Prove2me | solution 1 for RootFieldNumerics.pa_degFl_sum_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:29:59.158842+00:00
-- url     : https://prove2.me/submissions/31cf3fbe-500a-4ac9-baa9-bda7f5e16207

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_b1.hex_72.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagDegreeLinearFunctionals
import Definitions.hex_f3.hex_15.Def_Development_WeilBound_CoreStatements_FlagImmersions_DegFlPowerSumMul
import Definitions.hex_58.hex_7e.Def_Development_WeilBound_CoreStatements_FlagImmersions_ShiftPowerSumMul
import Theorems.hex_51.hex_3b.Thm_RootFieldNumerics_pa_pderiv_pk
import Theorems.hex_1a.hex_a9.Thm_RootFieldNumerics_degFl_power_sum_mul
import Theorems.hex_46.hex_6e.Thm_RootFieldNumerics_pa_degFlL_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics
namespace RootFieldNumerics
theorem _root_.solution {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ} (s : Finset (Fin N)) (τ σ : Ψ) (k : ℕ)
    (Q : RP Ψ N) (hk : 1 ≤ k) :
    degFl (∑ i ∈ s, pderiv (σ, i) (pk τ k * Q)) =
      if σ = τ then k * degFl ((∑ i ∈ s, X (τ, i) ^ (k - 1)) * Q) else 0 := by
  have hlin : ∀ F : RP Ψ N, degFl F = pa_degFlL Ψ N F := fun F => (pa_degFlL_apply F).symm
  have hd : ∀ i, pderiv (σ, i) (pk τ k * Q) =
      pderiv (σ, i) (pk τ k : RP Ψ N) * Q + pk τ k * pderiv (σ, i) Q := by
    intro i
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hd, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin, map_add, ← hlin, ← hlin, degFl_power_sum_mul Ψ N τ k _ hk, add_zero]
  by_cases h : σ = τ
  · subst h
    simp only [pa_pderiv_pk, if_true]
    have hsum : (∑ i ∈ s, C (k : ℝ) * X (σ, i) ^ (k - 1) * Q : RP Ψ N) =
        (k : ℝ) • ((∑ i ∈ s, X (σ, i) ^ (k - 1)) * Q) := by
      rw [MvPolynomial.smul_eq_C_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum, hlin, map_smul, ← hlin, smul_eq_mul]
  · simp only [pa_pderiv_pk, if_neg h, zero_mul, Finset.sum_const_zero]
    rw [hlin, map_zero]
end RootFieldNumerics
