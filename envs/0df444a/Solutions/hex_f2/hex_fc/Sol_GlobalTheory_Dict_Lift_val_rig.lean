-- Prove2me | solution 1 for GlobalTheory.Dict.Lift.val_rig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:16:35.965553+00:00
-- url     : https://prove2.me/submissions/5bc656fb-0a89-404d-9ad8-0e483dd923bb

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftOfProjective
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Theorems.hex_79.hex_ee.Thm_GlobalTheory_Dict_Lift_val_res
import Theorems.hex_8e.hex_7c.Thm_GlobalTheory_Dict_Lift_val_pullU
import Theorems.hex_f8.hex_77.Thm_GlobalTheory_Dict_Lift_mem_wchart
import Theorems.hex_48.hex_7d.Thm_GlobalTheory_Dict_Lift_val_linCombIso
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Lift
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G']
namespace GlobalTheory.Dict.Lift
theorem _root_.solution [IsCommMonObj G] [IsCommMonObj G'] (m : CubeMap G' G) (L : RigLB G) (L' : RigLB G')
    (w : LB.Iso L'.L (L.L.pull m.F))
    (hw : LB.Gen.Maps (LB.linCombIso w (K := PUnit) (fun _ => eSec G') (fun _ => 1)) L'.rig (m.rigPull L.L L.rig))
    (x' : Sp ℂ ⟶ (𝟙_ (Over S')).left) (a : L.L.ι) (j : L'.L.ι)
    (ha : ⊤ ≤ ((x' ≫ eSec G') ≫ m.F) ⁻¹ᵁ L.L.U a) (hj : ⊤ ≤ (x' ≫ eSec G') ⁻¹ᵁ L'.L.U j) :
    valAt' (x' ≫ m.e) ((L.L.pull (eSec G)).U (fun _ => a)) (L.rig.s (fun _ => a)).val =
      wv w (x' ≫ eSec G') a j * valAt' x' ((L'.L.pull (eSec G')).U (fun _ => j)) (L'.rig.s (fun _ => j)).val := by
  have h1 : ⊤ ≤ x' ⁻¹ᵁ LB.wchart (L.L.pull m.F) (fun _ : PUnit => eSec G') (fun _ _ => a) :=
    (mem_wchart x' _ _ _).2 fun _ => (mem_wchart _ _ _ _).2 fun _ => ha
  have h : ⊤ ≤ x' ⁻¹ᵁ (LB.wchart (L.L.pull m.F) (fun _ : PUnit => eSec G') (fun _ _ => a) ⊓
      LB.wchart L'.L (fun _ : PUnit => eSec G') (fun _ => j)) :=
    (top_le_preimage_inf _ _ _).2 ⟨h1, (mem_wchart x' _ _ _).2 fun _ => hj⟩
  have e := congrArg (fun u => valAt' x' _ (Units.val u)) (hw (fun _ _ => a, fun _ => j))
  refine Eq.trans ?_ (e.trans ((valAt'_mul x' _ _ _).trans (congrArg₂ (· * ·) ?_ (val_res x' _ _ h))))
  · exact ((val_res x' _ _ h).trans ((val_res x' _ _ h1).trans (val_pullU x' m.e _ _))).symm
  · exact val_linCombIso (K := PUnit) w (eSec G') x' (fun _ => a) j h
end GlobalTheory.Dict.Lift
