-- Prove2me | solution 1 for GlobalTheory.T.norm_heckeEigenvalue_le_card_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:26:43.492354+00:00
-- url     : https://prove2.me/submissions/9805badd-ba4d-4710-b1ee-3f57ff376083

import Mathlib
import Definitions.hex_78.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHeckeEigenvalueLeCardCosets
import Mathlib
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_d9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormHeckeEigenvalueLeCardCosetsStatement
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_54.hex_b6.Thm_GlobalTheory_LFun_norm_le_card_of_heckeVec_eq_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] (K : Subgroup G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (Bf : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ), (∀ x y, Bf y x = starRingEnd ℂ (Bf x y)) → (∀ x, x ≠ 0 → 0 < (Bf x x).re) → (∀ g x y, Bf (ρ g x) (ρ g y) = Bf x y) → ∀ (h : G → ℂ) (x : V) (c : ℂ), (∀ g, ‖h g‖ ≤ 1) → {q : G ⧸ K | h q.out ≠ 0}.Finite → x ≠ 0 → GlobalTheory.LFun.heckeVec ρ K h x = c • x → ‖c‖ ≤ Nat.card {q : G ⧸ K // h q.out ≠ 0} := by
  first | exact @GlobalTheory.LFun.norm_le_card_of_heckeVec_eq_smul | exact GlobalTheory.LFun.norm_le_card_of_heckeVec_eq_smul | (intros; apply GlobalTheory.LFun.norm_le_card_of_heckeVec_eq_smul <;> assumption)
end _root_.GlobalTheory.T
