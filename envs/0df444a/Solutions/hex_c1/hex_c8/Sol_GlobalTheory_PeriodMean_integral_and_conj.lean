-- Prove2me | solution 1 for GlobalTheory.PeriodMean.integral_and_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:29:30.688049+00:00
-- url     : https://prove2.me/submissions/012895e7-05b9-4043-8a38-f8f81ebb8465

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_90.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionaryStatement
import Definitions.hex_ff.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MeanLogLieNormSqEqMeanLogEta
import Definitions.hex_95.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldDefiningCmCurveHoms
import Definitions.hex_d3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurvesOfWeierstrassCurves
import Definitions.hex_42.hex_40.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEllipticCurvePolarisedLatticeFamilyStatement
import Definitions.hex_62.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVarietyStatement
import Definitions.hex_c0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditionalStatement
import Definitions.hex_13.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SemiAbelianHomExtensionDvrStatement
import Definitions.hex_1b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_QCoreGlobPf
import Definitions.hex_e0.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanLogPeriodConjugatesEqChowlaSelberg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_f7.hex_ed.Thm_GlobalTheory_CommonField_Curve_isTangent
import Theorems.hex_97.hex_b2.Thm_GlobalTheory_CommonField_HomOf_fibre
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_95.hex_ad.Thm_GlobalTheory_EllipticHom_multiplier_iff_exists_hom
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_61.hex_99.Thm_GlobalTheory_T_abelianScheme_laws_unconditional
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_T_isIntegral_derivative_curve_hom_good_reduction
import Theorems.hex_86.hex_b6.Thm_GlobalTheory_T_semiAbelian_hom_extension_dvr
import Theorems.hex_7f.hex_16.Thm_GlobalTheory_T_thetaUniformisation_complexAbelianVariety
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_05.hex_a5.Thm_GlobalTheory_curve_lattice_baseChange
import Theorems.hex_8e.hex_36.Thm_GlobalTheory_existsUnique_isVecOver
import Theorems.hex_d1.hex_81.Thm_GlobalTheory_exists_isPolFibre
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodMean
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CommonField
open scoped UpperHalfPlane nonZeroDivisors
namespace GlobalTheory.PeriodMean
theorem _root_.solution {k N : IntermediateField ℚ ℂ} [NumberField k] [NumberField N]
    {P Q : Out.PolAV (Sp (𝓞 k))} {v : epsR (𝓞 k) ⟶ P.A} {t : epsR (𝓞 k) ⟶ Q.A}
    {L L' : (𝓞 k →+* ℂ) → PeriodPair} (hP : Curve P v L) (hQ : Curve Q t L') (hk : k ≤ N) {a : N}
    (h : DefinedOver (algebraMap (𝓞 k) k) P v Q t N a) :
    IsIntegral ℤ a ∧ ∀ s : N →+* ℂ,
      ∀ z ∈ (L (s.comp ((IntermediateField.inclusion hk).toRingHom.comp (algebraMap (𝓞 k) k)))).lattice,
        s a * z ∈ (L' (s.comp ((IntermediateField.inclusion hk).toRingHom.comp (algebraMap (𝓞 k) k)))).lattice := by
  have hU := GlobalTheory.T.thetaUniformisation_complexAbelianVariety
  have hB := GlobalTheory.T.abelianScheme_laws_unconditional.1.polBaseChange
  obtain ⟨_, b, hb, h⟩ := h
  obtain rfl : b = a := Subtype.ext hb
  refine ⟨?_, fun s => (EllipticHom.multiplier_iff_exists_hom hU hB _ P Q v t _ _ _ _ hP.1 hQ.1 hP.isTangent
    hQ.isTangent (hP.2.2.2 _) (hQ.2.2.2 _)).2 (h.up hB s)⟩
  let i : k →+* N := (IntermediateField.inclusion hk).toRingHom
  let f : 𝓞 k →+* 𝓞 N := RingOfIntegers.mapRingHom i
  have ef : i.comp (algebraMap (𝓞 k) k) = (algebraMap (𝓞 N) N).comp f := RingHom.ext fun _ => rfl
  obtain ⟨P', φ, hφ⟩ := exists_isPolFibre hB f P
  obtain ⟨Q', ψ, hψ⟩ := exists_isPolFibre hB f Q
  obtain ⟨v', hv, -⟩ := existsUnique_isVecOver hφ.2.1.1 v
  obtain ⟨t', ht, -⟩ := existsUnique_isVecOver hψ.2.1.1 t
  exact GlobalTheory.T.isIntegral_derivative_curve_hom_good_reduction GlobalTheory.T.semiAbelian_hom_extension_dvr hB N P' Q' v' t' b (hv.isTangent hφ.2.1 hP.isTangent)
    (curve_lattice_baseChange _ Q t L' _ f Q' ψ t' hQ hψ ht).2.2.1 (HomOf.fibre (ef ▸ h) hφ hψ hv ht)
end GlobalTheory.PeriodMean
