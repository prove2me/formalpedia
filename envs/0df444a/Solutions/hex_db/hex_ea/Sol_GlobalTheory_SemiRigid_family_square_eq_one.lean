-- Prove2me | solution 1 for GlobalTheory.SemiRigid.family_square_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:28:25.057538+00:00
-- url     : https://prove2.me/submissions/54ef7ec5-644b-43a7-84e0-3b8624b9f0ba

import Mathlib
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_61.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_OneTmulNeZeroOfDomain
import Definitions.hex_18.hex_65.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsNoetherianModelOfSmooth
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIsoAppTopOfIsAffine
import Definitions.hex_c9.hex_77.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_EqCompSectionOfSurjectiveAppTop
import Definitions.hex_7a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SurjectiveAppOfIsAbelianScheme
import Definitions.hex_ea.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExtOfForallQuotient
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_ab.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GroupRingHomConstOfLaurent
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Theorems.hex_87.hex_61.Thm_GlobalTheory_SemiRigid_square_eq_one
import Theorems.hex_bd.hex_12.Thm_GlobalTheory_SemiRigid_ext_of_geometric_fibres
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_4d.hex_c4.Thm_GlobalTheory_smooth_tensorObj_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Semi.Rosenlicht
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SemiRigid
open SplitTorus
variable {S : Scheme.{0}}
namespace GlobalTheory.SemiRigid
theorem _root_.solution [IsReduced S] {G H : Over S} [GrpObj G] [GrpObj H]
    (hG : IsSemiAbelian G) (hH : IsSemiAbelian H) (f : G ⊗ G ⟶ H) (h₁ : lift (𝟙 G) 1 ≫ f = 1)
    (h₂ : lift 1 (𝟙 G) ≫ f = 1) : f = 1 := by
  have := hG.smooth
  have := hH.separated
  have := smooth_tensorObj_hom G G
  have : IsReduced (G ⊗ G).left := isReduced_of_smooth_of_isReduced (G ⊗ G).hom
  refine ext_of_geometric_fibres fun Ω _ _ p ↦ ?_
  obtain ⟨D⟩ := hG.fibres Ω p
  obtain ⟨E⟩ := hH.fibres Ω p
  let F := Over.pullback p
  have := square_eq_one D E (Functor.LaxMonoidal.μ F G G ≫ F.map f)
    (by rw [← F.map_id, ← F.map_one, Functor.Monoidal.lift_μ_assoc, ← F.map_comp, h₁, F.map_one])
    (by rw [← F.map_id, ← F.map_one, Functor.Monoidal.lift_μ_assoc, ← F.map_comp, h₂, F.map_one])
  rw [← cancel_epi (Functor.LaxMonoidal.μ F G G), this, F.map_one, MonObj.comp_one]
end GlobalTheory.SemiRigid
