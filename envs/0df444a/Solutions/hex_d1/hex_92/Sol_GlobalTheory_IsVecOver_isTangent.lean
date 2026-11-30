-- Prove2me | solution 1 for GlobalTheory.IsVecOver.isTangent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:55:45.150886+00:00
-- url     : https://prove2.me/submissions/a9f3277f-bcf3-4724-beef-eff14187fe0d

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ModularJExpansionAndPolynomialAndIsIntegral
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DedekindZetaEqSumRealEisenstein
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Theorems.hex_3f.hex_70.Thm_GlobalTheory_spMap_comp_spMap
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped UpperHalfPlane
open GlobalTheory
variable {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory
namespace IsVecOver
theorem _root_.solution {f : R →+* R'} {A : Over (Sp R)} {A' : Over (Sp R')} [GrpObj A] [GrpObj A']
    {φ : A'.left ⟶ A.left} (hφ : IsGrpPullback A' A (spMap f) φ) {v : epsR R ⟶ A} {v' : epsR R' ⟶ A'}
    (h : IsVecOver f φ v v') (hv : IsTangent v) : IsTangent v' := by
  refine hφ.1.hom_ext ?_ ?_
  · have e := PolBaseChange.eSec_comm hφ
    unfold eSec at e
    rw [Category.assoc, h, e, ← hv, ← Category.assoc, ← Category.assoc]
    congr 1
    refine (spMap_comp_spMap _ _).trans (Eq.trans ?_ (spMap_comp_spMap _ _).symm)
    congr 1
    ext a <;> simp [Chart.dualMapR, TrivSqZeroExt.algebraMap_eq_inl]
  · rw [Category.assoc, Over.w v', Over.w η[A']]
    refine (spMap_comp_spMap _ _).trans ?_
    refine Eq.trans ?_ (Spec.map_id (CommRingCat.of R'))
    congr 1
end IsVecOver
end GlobalTheory
