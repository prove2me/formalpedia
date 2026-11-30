-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InitialCoh.val_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:29:28.284683+00:00
-- url     : https://prove2.me/submissions/486496cb-872d-41f8-89da-f170d3f72087

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_6f.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolution
import Theorems.hex_29.hex_4b.Thm_GlobalTheory_CompanionTheory_InitialCoh_pre_map
import Theorems.hex_13.hex_6c.Thm_GlobalTheory_CompanionTheory_InitialCoh_map_homOfLE_source_eq
import Theorems.hex_16.hex_34.Thm_GlobalTheory_CompanionTheory_InitialCoh_val_congr
import Theorems.hex_20.hex_78.Thm_GlobalTheory_CompanionTheory_InitialCoh_face_succ_pre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InitialCoh
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {T₀ : C}
namespace GlobalTheory.CompanionTheory.InitialCoh
theorem _root_.solution (F : C ⥤ ModuleCat.{w} R) (h : Limits.IsInitial T₀) {n : ℕ} (y : Cn F (n + 1))
    (s : ComposableArrows C (n + 1)) (i : Fin (n + 2)) :
    (F.map (toLast i.succ (pre h s))).hom (y (face i.succ (pre h s))) =
      (F.map (toLast i s)).hom (y (pre h (face i s))) := by
  have e : i.succ.succAbove (Fin.last (n + 1)) = (i.succAbove (Fin.last n)).succ := by
    rw [← Fin.succ_last, Fin.succ_succAbove_succ]
  exact val_congr F y (face_succ_pre h s i) (toLast i.succ (pre h s)) (toLast i s)
    ((map_homOfLE_source_eq (pre h s) _ (Fin.succ_le_succ_iff.2 (Fin.le_last _)) e).trans
      (congrArg (fun g => eqToHom _ ≫ g) (pre_map h s _ _ (Fin.le_last _))))
end GlobalTheory.CompanionTheory.InitialCoh
