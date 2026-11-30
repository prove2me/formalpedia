-- Prove2me | solution 1 for GlobalTheory.KZ.siegel_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:22:04.190544+00:00
-- url     : https://prove2.me/submissions/857b48db-5853-4491-8112-77a07244bc26

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_5f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitIndexAddIntVectorStatement
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelInvariantPrincipalCongruence
import Theorems.hex_09.hex_00.Thm_GlobalTheory_KZ_act_sub_int_of_Gamma
import Theorems.hex_10.hex_be.Thm_GlobalTheory_T_siegelUnitInTower_sl_action_rowVector
import Theorems.hex_79.hex_43.Thm_GlobalTheory_T_smoothedSiegelUnit_index_add_intVector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.KZ GlobalTheory.Sieg
open GlobalTheory GlobalTheory.KZ
namespace GlobalTheory.KZ
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Tower Ω ε) (c : ℕ)
    (x : Fin 2 → ℚ) (M : ℕ), admitted c x → 0 < M → (∃ a b : ℤ, x 0 = a / M ∧ x 1 = b / M) →
    ∀ γ ∈ CongruenceSubgroup.Gamma M, T.sl (ofSL γ) (siegel T c x) = siegel T c x := by
  intro Ω _ _ _ ε T c x M hx hM hden γ hγ
  rw [GlobalTheory.T.siegelUnitInTower_sl_action_rowVector Ω ε T c x γ hx]
  obtain ⟨n, hn⟩ := act_sub_int_of_Gamma x M hM hden γ hγ
  have hs : sgC c (act x γ) = sgC c x := by
    rw [hn]; funext z; exact GlobalTheory.T.smoothedSiegelUnit_index_add_intVector c x n _ hx
  unfold siegel
  rw [hs]
end GlobalTheory.KZ
