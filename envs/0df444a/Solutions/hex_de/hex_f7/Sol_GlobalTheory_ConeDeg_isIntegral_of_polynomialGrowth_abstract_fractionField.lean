-- Prove2me | solution 1 for GlobalTheory.ConeDeg.isIntegral_of_polynomialGrowth_abstract_fractionField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:30.773887+00:00
-- url     : https://prove2.me/submissions/cd0aa8d8-147e-4ea7-9623-0818d8cf8cb0

import Mathlib
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_a3.hex_30.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsAlgebraicIndependentGenericPoint
import Definitions.hex_ed.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjPointIdealMemProjComponentsOfIsProjPureDim
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormDegreeLeHilbertDegreeEvalNeZero
import Definitions.hex_62.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSystemHilbertFunctionEqFinrankConePieceStatement
import Definitions.hex_a6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLimsupOfEventuallyPolynomialStatement
import Definitions.hex_5d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormOfHomogeneousPrimeKrullDimStatement
import Definitions.hex_48.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyConeIdealEqFieldDegreeStatement
import Definitions.hex_66.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldDegreeLeChowFormDegreeAlgebraicPointStatement
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormDegreeLeFieldDegreeAlgebraicPointStatement
import Definitions.hex_2b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealQuotientHilbertPolyMapBaseChangeStatement
import Definitions.hex_5d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimeMapRationalFunctionsGenericLinearFormNotMStatement
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeSaturationGenericHyperplaneSectionStatement
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousAndHilbertPolyEqOfPrimeInSaturationStatement
import Definitions.hex_37.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChowFormGenericHyperplaneSectionStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConductorNeZeroFiniteTypeCharZeroStatement
import Definitions.hex_41.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLinearSystemConeAlgebraIffCoeffStatement
import Definitions.hex_14.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankGrowthLimsupShiftLeStatement
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroForallComplexPointExtendStatement
import Definitions.hex_b4.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplexPointNormLtOfNotIsUnitStatement
import Definitions.hex_e9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegrality
import Theorems.hex_9d.hex_03.Thm_GlobalTheory_ConeDeg_isUnit_of_growth
import Theorems.hex_09.hex_21.Thm_GlobalTheory_ConeDeg_isIntegral_of_isUnit_inv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConeDeg
open MvPolynomial GlobalTheory.ChowHt GlobalTheory.CompHt GlobalTheory.DegCmp Filter
open scoped ENNReal
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ConeDeg
theorem _root_.solution {K R A L : Type} [Field K] [CommRing R] [Nontrivial R] [CommRing A] [Field L]
    [Algebra K R] [Algebra K A] [Algebra R A] [Algebra A L] [Algebra R L] [Algebra K L] [IsScalarTower K R A]
    [IsScalarTower R A L] [IsScalarTower K A L] [IsScalarTower K R L] [Algebra.FiniteType K R] [Algebra.FiniteType K A]
    (σ : K →+* ℂ) {n k : ℕ} {w : Fin n → R} {s : A} {C : ℝ}
    (h : ∀ φ : A →+* ℂ, φ.comp (algebraMap K A) = σ → ‖φ s‖ ≤ C * (1 + ∑ i, ‖φ (algebraMap R A (w i))‖) ^ k) :
    IsIntegral R (algebraMap A L s) := by
  rcases eq_or_ne (algebraMap A L s) 0 with h0 | hx0
  · exact h0 ▸ isIntegral_zero
  refine isIntegral_of_isUnit_inv hx0 ?_
  let B := Algebra.adjoin R {(algebraMap A L s)⁻¹}
  let A' := Algebra.adjoin A {(algebraMap A L s)⁻¹}
  have hx : (algebraMap A L s)⁻¹ ∈ A' := Algebra.subset_adjoin rfl
  have hle' : B ≤ A'.restrictScalars R := Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
  have hle : ∀ x ∈ B, x ∈ A' := fun x hx => hle' hx
  let _ : Algebra B A' := (RingHom.codRestrict B.val.toRingHom A' fun x => hle x x.2).toAlgebra
  have : IsScalarTower K B A' := .of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K A A', IsScalarTower.algebraMap_apply K R B]
    exact Subtype.ext ((IsScalarTower.algebraMap_apply K A L c).symm.trans (IsScalarTower.algebraMap_apply K R L c))
  have : Algebra.FiniteType R B := .adjoin_of_finite (Set.finite_singleton _)
  have : Algebra.FiniteType A A' := .adjoin_of_finite (Set.finite_singleton _)
  have : Algebra.FiniteType K B := .trans (S := R) inferInstance inferInstance
  have : Algebra.FiniteType K A' := .trans (S := A) inferInstance inferInstance
  have : Algebra.FiniteType B A' := .of_restrictScalars_finiteType K B A'
  exact isUnit_of_growth (B := B) (algebraMap A A') (fun x y hxy => Subtype.ext (congrArg (fun z : A' => (z : L)) hxy)) σ h
    (fun i => algebraMap R B (w i)) _
    (fun c => (IsScalarTower.algebraMap_apply K A A' c).symm.trans (IsScalarTower.algebraMap_apply K B A' c))
    (fun i => Subtype.ext (IsScalarTower.algebraMap_apply R A L _).symm) (Subtype.ext (mul_inv_cancel₀ hx0))
end GlobalTheory.ConeDeg
