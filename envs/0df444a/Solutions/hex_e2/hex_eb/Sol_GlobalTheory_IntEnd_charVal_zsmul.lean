-- Prove2me | solution 1 for GlobalTheory.IntEnd.charVal_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:44:12.087399+00:00
-- url     : https://prove2.me/submissions/9b820d20-6d19-4eac-bc94-e73f708ec281

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Theorems.hex_c0.hex_4e.Thm_GlobalTheory_IntEnd_zsmul_b
import Theorems.hex_72.hex_54.Thm_GlobalTheory_TorusExt_add_val
import Theorems.hex_9b.hex_fc.Thm_GlobalTheory_TorusExt_zero_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.IntEnd
variable {R : Type} [CommRing R] [IsDomain R]
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
variable {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.IntEnd
theorem _root_.solution {n : ℤ} {χ : D.X} {u} (hu : IsCmp D n χ u) (g : GtPtF D F) {y J} (hJ : Good D.P.L y J) :
    charVal (n • g) χ y J = charVal g (n • χ) y J * val u g.b.left y J := by
  refine hu.2 _ g.b y J hJ (fun k => charVal g (k • χ) y J) (fun k => charVal (k • g) χ y J) (charVal g χ y J)
    ?_ ?_ (fun k => ?_) (fun k => ?_)
  · exact (congrArg (fun w => charVal g w y J) (zero_zsmul χ)).trans (charVal_zero g hJ)
  · exact (congrArg (fun w => charVal w χ y J) (zero_zsmul g)).trans (zero_val χ hJ)
  · have h := charVal_add g hJ (k • χ) χ
    rw [cPoint_zsmul, ← add_one_zsmul] at h
    exact h
  · have h := add_val (k • g) g χ hJ
    rw [zsmul_b, ← add_one_zsmul] at h
    exact h
end GlobalTheory.IntEnd
