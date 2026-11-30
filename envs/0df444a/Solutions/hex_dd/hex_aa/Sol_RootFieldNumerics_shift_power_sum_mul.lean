-- Prove2me | solution 1 for RootFieldNumerics.shift_power_sum_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:44:18.114093+00:00
-- url     : https://prove2.me/submissions/89954507-62a4-47b5-8b80-c42e60c70de0

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_b1.hex_72.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagDegreeLinearFunctionals
import Definitions.hex_f3.hex_15.Def_Development_WeilBound_CoreStatements_FlagImmersions_DegFlPowerSumMul
import Definitions.hex_58.hex_7e.Def_Development_WeilBound_CoreStatements_FlagImmersions_ShiftPowerSumMul
import Theorems.hex_f0.hex_82.Thm_RootFieldNumerics_pa_degFl_sum_pderiv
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
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ) (j : ℕ) (τ σ : Ψ) (k : ℕ) (Q : RP Ψ N), 1 ≤ k → Sh j σ (pk τ k * Q) = (if σ = τ then k * degFl (pkLow j τ (k - 1) * Q) else 0) ∧ Tot σ (pk τ k * Q) = (if σ = τ ∧ k = 1 then N * degFl Q else 0) := by
  intro Ψ _ _ N j τ σ k Q hk
  constructor
  · rw [Sh, pa_degFl_sum_pderiv _ τ σ k Q hk]
    rfl
  · rw [Tot, pa_degFl_sum_pderiv _ τ σ k Q hk]
    by_cases h : σ = τ
    · rw [if_pos h]
      rcases Nat.lt_or_ge 1 k with hk2 | hk1
      · have h0 : degFl ((∑ i : Fin N, X (τ, i) ^ (k - 1)) * Q : RP Ψ N) = 0 :=
          degFl_power_sum_mul Ψ N τ (k - 1) Q (by omega)
        rw [h0, mul_zero, if_neg (by omega)]
      · have hk' : k = 1 := le_antisymm hk1 hk
        subst hk'
        rw [if_pos ⟨h, rfl⟩]
        have hsum : ((∑ i : Fin N, X (τ, i) ^ (1 - 1)) * Q : RP Ψ N) = (N : ℝ) • Q := by
          simp [MvPolynomial.smul_eq_C_mul]
        rw [hsum, ← pa_degFlL_apply, map_smul, pa_degFlL_apply, smul_eq_mul]
        push_cast
        ring
    · rw [if_neg h, if_neg (fun h' => h h'.1)]
end RootFieldNumerics
