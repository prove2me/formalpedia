-- Prove2me | solution 1 for GlobalTheory.ZV.GraphSystem.nonzeroLocus_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:04:08.248172+00:00
-- url     : https://prove2.me/submissions/3cb946c7-355e-4845-ac2b-16ce782f8530

import Mathlib
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_24.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemSubringOfLocalInverse
import Theorems.hex_50.hex_4f.Thm_GlobalTheory_AmpleSpan_exists_chart_of_mem
import Theorems.hex_13.hex_7b.Thm_GlobalTheory_AmpleSpan_mem_nonzeroLocus_iff_gs
import Theorems.hex_a7.hex_d6.Thm_GlobalTheory_SegreCoord_gs_appLE
import Theorems.hex_db.hex_4e.Thm_GlobalTheory_nonzeroLocus_eq_of
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory.ZV
noncomputable section
open GlobalTheory GlobalTheory.ZV GlobalTheory.ZV.GraphSystem
open GlobalTheory.CechPic GlobalTheory.EndOnTorsion GlobalTheory.AmpleSpan
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.ZV.GraphSystem
theorem _root_.solution (M : LB X) (f : Y ⟶ X) (s : M.Sec) :
    Out.nonzeroLocus (RepBC.secPull M f s) = f ⁻¹ᵁ Out.nonzeroLocus s := by
  refine nonzeroLocus_eq_of _ _ (fun y hy => ?_) fun y k hk => ?_
  · obtain ⟨j, hj⟩ := exists_chart_of_mem s hy
    exact ⟨fun _ => j, mem_pull.2 hj⟩
  · have e : gs (𝟙 Y) y _ ((RepBC.secPull M f s).f k) = gs f y _ (s.f (k PUnit.unit)) :=
      SegreCoord.gs_appLE f y _ hk _
    rw [e]
    exact (mem_nonzeroLocus_iff_gs s f y (mem_pull.1 hk)).symm
end GlobalTheory.ZV.GraphSystem
