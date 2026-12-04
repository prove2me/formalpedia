-- Prove2me | solution 1 for GlobalTheory.FamGlue.shape_of_minimalPrimes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:07:53.770421+00:00
-- url     : https://prove2.me/submissions/ff49a71b-496a-4bb2-ad58-de27033c6a18

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
import Definitions.hex_af.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullbackStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullbackStatement
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnitStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_e8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyFromVeryDensePointsStatement
import Definitions.hex_1f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescent
import Definitions.hex_b4.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VeryDenseClosedPointObjectsOfMinimalPrimesStatement
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenericObjectMinimalPrimeModuliChartStatement
import Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelIsoUniqueOfDenseCommonFibresStatement
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SectionCoordinateVectorExistsLocallyStatement
import Definitions.hex_9e.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSectionCoordinateVectorOfLocallyOnRingStatement
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_4c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapeOfGenericPointStatement
import Definitions.hex_5d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianSchemeStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCoverStatement
import Definitions.hex_00.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyOverThetaPointScheme
import Theorems.hex_ce.hex_2b.Thm_GlobalTheory_FamGlue_exists_spMap
import Theorems.hex_a0.hex_76.Thm_GlobalTheory_FamGlue_range_spMap_field
import Theorems.hex_62.hex_72.Thm_GlobalTheory_FamGlue_tpull
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_FamGlue_tcomp
import Theorems.hex_22.hex_c6.Thm_GlobalTheory_FamGlue_shape_pull
import Theorems.hex_bc.hex_72.Thm_GlobalTheory_FamGlue_shape_of_fibres
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_17.hex_ad.Thm_GlobalTheory_RepUniq_exists_spMap
import Theorems.hex_7b.hex_29.Thm_GlobalTheory_T_thetaLevelShape_of_generic_point
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_04.hex_31.Thm_GlobalTheory_ZM_CoordChart_exists_spMap
import Theorems.hex_12.hex_b3.Thm_GlobalTheory_ZM_DenseFib_exists_spMap
import Theorems.hex_67.hex_af.Thm_GlobalTheory_ZM_RepMap_exists_spMap
import Theorems.hex_c6.hex_3b.Thm_P2M_GlobalTheory_ThetaClosed_spMap_comp__cc2d372c5419
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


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
noncomputable section
open GlobalTheory GlobalTheory.FamGlue
open ShapePull ThetaClosed
variable {o : Type} [CommRing o] {g k : ℕ} {J : Type} {b : TBase o k}
  {Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} {κ : ℕ}
namespace GlobalTheory.FamGlue
theorem _root_.solution (h₁ : Out.Laws) (h₂ : Out.Laws2) {R : Type} [CommRing R] [IsNoetherianRing R]
    [_root_.IsReduced R] {s : Sp R ⟶ Sp o} (t : TObj g k J b s)
    (H : ∀ q ∈ minimalPrimes R, ∃ (K : Type) (_ : Field K) (y : R →+* K) (s' : Sp K ⟶ Sp o) (t' : TObj g k J b s'),
      RingHom.ker y = q ∧ TMap t' t (spMap y) ∧ t'.Shape Mat κ) : t.Shape Mat κ := by
  refine shape_of_fibres h₁ t fun K _ _ x => ?_
  obtain ⟨x, rfl⟩ := exists_spMap x
  have := RingHom.ker_isPrime x
  obtain ⟨q, hq, hle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := RingHom.ker x) bot_le
  obtain ⟨K', _, y, s', t', rfl, hm, hs⟩ := H q hq
  have := RingHom.ker_isPrime y
  obtain ⟨tq, htq⟩ := tpull t (spMap (Ideal.Quotient.mk (RingHom.ker y))) _ rfl
  have hq : tq.Shape Mat κ := by
    refine T.thetaLevelShape_of_generic_point h₁ h₂ o g k J b Mat κ _ _ tq K' (spMap (RingHom.kerLift y)) s' t' ?_
      ((tcomp htq ((spMap_comp' _ _).trans (congrArg spMap (RingHom.ext fun r => RingHom.kerLift_mk y r)))).2 hm) hs
    rw [range_spMap_field, genericPoint_eq_bot_of_affine]
    congr 1
    exact PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot _).1 (RingHom.kerLift_injective y))
  have e : spMap (Ideal.Quotient.lift (RingHom.ker y) x hle) ≫ spMap (Ideal.Quotient.mk (RingHom.ker y)) = spMap x :=
    (spMap_comp' _ _).trans (congrArg spMap (RingHom.ext fun r => rfl))
  obtain ⟨u, hu⟩ := tpull tq (spMap (Ideal.Quotient.lift (RingHom.ker y) x hle)) (spMap x ≫ s)
    (by rw [← Category.assoc, e])
  exact ⟨u, (tcomp htq e).1 hu, shape_pull hu hq⟩
end GlobalTheory.FamGlue
