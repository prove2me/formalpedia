-- Prove2me | solution 1 for GlobalTheory.T.ramificationJumpSum_comap_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:06.043742+00:00
-- url     : https://prove2.me/submissions/14dcb94d-f7c6-45db-a64d-28d22d7b4b0b

import Mathlib
import Definitions.hex_95.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumComapInjective
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_5d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationJumpSumComapInjectiveStatement
import Theorems.hex_c1.hex_c6.Thm_GlobalTheory_PMon_Ram_jumpSum_comap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G G' : Type) [Group G] [Group G'] (j : G' →* G) (R : ℕ → Subgroup G) (B : Subgroup G), Function.Injective j → jumpSum (fun t => (R t).comap j) ⊤ (B.comap j) = jumpSum R j.range B := by
  first | exact @GlobalTheory.PMon.Ram.jumpSum_comap_injective | exact GlobalTheory.PMon.Ram.jumpSum_comap_injective | (intros; apply GlobalTheory.PMon.Ram.jumpSum_comap_injective <;> assumption)
end _root_.GlobalTheory.T
