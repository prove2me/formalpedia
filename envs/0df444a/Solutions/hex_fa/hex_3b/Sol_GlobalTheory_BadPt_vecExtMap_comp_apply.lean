-- Prove2me | solution 1 for GlobalTheory.BadPt.vecExtMap_comp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:40:01.838571+00:00
-- url     : https://prove2.me/submissions/20ce6a45-1afe-41ad-9578-65b4ac807902

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_37.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisiblePolarizationLiftGenericFibre
import Theorems.hex_82.hex_51.Thm_GlobalTheory_PDivGroup_rigExtMap_comp
import Theorems.hex_a4.hex_d2.Thm_GlobalTheory_PDivGroup_rigToExt_rigExtMap
import Theorems.hex_c9.hex_13.Thm_GlobalTheory_PDivGroup_rigToExt_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.BadPt
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G H L : PDivGroup p O}
namespace GlobalTheory.BadPt
theorem _root_.solution (f : G ⟶ H) (g : H ⟶ L) (x : L.VecExt) :
    vecExtMap (f ≫ g) x = vecExtMap f (vecExtMap g x) := by
  obtain ⟨y, rfl⟩ := L.rigToExt_surjective x
  rw [← rigToExt_rigExtMap, ← rigToExt_rigExtMap, ← rigToExt_rigExtMap, rigExtMap_comp,
    LinearMap.comp_apply]
end GlobalTheory.BadPt
