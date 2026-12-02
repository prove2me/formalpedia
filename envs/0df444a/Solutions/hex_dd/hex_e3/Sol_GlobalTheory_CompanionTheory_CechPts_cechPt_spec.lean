-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechPts.cechPt_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:30:18.798919+00:00
-- url     : https://prove2.me/submissions/6d1642d8-bbcf-459c-b5bf-cf5237348d98

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_6a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompOfCechPt
import Theorems.hex_0a.hex_d5.Thm_GlobalTheory_CompanionTheory_CechPts_compOf_comp
import Theorems.hex_d8.hex_28.Thm_GlobalTheory_CompanionTheory_CechPts_ext_comp
import Theorems.hex_41.hex_0d.Thm_GlobalTheory_CompanionTheory_CechPts_baseOf_cechPt
import Theorems.hex_9b.hex_80.Thm_GlobalTheory_CompanionTheory_CechPts_compOf_cechPt
import Theorems.hex_6a.hex_1f.Thm_GlobalTheory_CompanionTheory_CechPts_baseOf_res
import Theorems.hex_bf.hex_ee.Thm_GlobalTheory_CompanionTheory_CechPts_compOf_res
import Theorems.hex_52.hex_dd.Thm_GlobalTheory_CompanionTheory_CechPts_baseOf_along
import Theorems.hex_2d.hex_6e.Thm_GlobalTheory_CompanionTheory_CechPts_compOf_along
import Theorems.hex_35.hex_01.Thm_GlobalTheory_CompanionTheory_CechPts_map_aug

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechPts
open CategoryTheory.Limits
variable {Y X : Scheme.{0}} (f : Y ⟶ X)
namespace GlobalTheory.CompanionTheory.CechPts
theorem _root_.solution : CrystallineSemistableComparison.E.CechPt := by
  intro Y X f k U
  refine ⟨fun z => ⟨baseOf f z, compOf f z, compOf_comp f z, ?_⟩, ?_, ?_⟩
  · exact ext_comp f _ _ (baseOf_cechPt f _ _ _).symm fun i => (compOf_cechPt f _ _ _ i).symm
  · intro x y h x' y' h' e
    funext i
    rw [← compOf_cechPt f x y h i, e, compOf_cechPt]
  · intro x y h
    refine ⟨?_, ?_, ?_⟩
    · rw [map_aug, baseOf_cechPt]
    · intro V g
      apply ext_comp
      · rw [baseOf_res, baseOf_cechPt, baseOf_cechPt]
      · intro i
        rw [compOf_res, compOf_cechPt, compOf_cechPt]
    · intro p θ
      apply ext_comp
      · rw [baseOf_along, baseOf_cechPt, baseOf_cechPt]
      · intro i
        rw [compOf_along, compOf_cechPt, compOf_cechPt]
end GlobalTheory.CompanionTheory.CechPts
