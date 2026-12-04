-- Prove2me | solution 1 for GlobalTheory.Ex.CoordSeries.summable_vt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:20:51.038145+00:00
-- url     : https://prove2.me/submissions/cf633219-e9e6-40d6-9002-49dfc48c53e0

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_8e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralDegenerationValues
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusTorsionPointsCorrespondValues
import Definitions.hex_1d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FamiliesValuesCorrespond
import Definitions.hex_cb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationValuesIntOfAdmissibleBaseStatement
import Definitions.hex_53.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasSumOfAdicSumUnitBallExtensionStatement
import Definitions.hex_e2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQTStatement
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasSumGradedOfMulDegreeStatement
import Definitions.hex_d1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProductOfSectionsExpandsToConvolution
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_8f.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionMapsCompatibleInLevelStatement
import Definitions.hex_b9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionPullbackSectionEndomorphism
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_19.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SymmetricLiftOddOrderActsAsExpansionOperator
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_b2.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsActValue
import Definitions.hex_76.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionCoordinatesEqDegenerationSeries
import Theorems.hex_03.hex_43.Thm_GlobalTheory_Ex_CoordSeries_vF_ne
import Theorems.hex_fc.hex_41.Thm_GlobalTheory_Ex_CoordSeries_coef_theta
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_3a.hex_a7.Thm_GlobalTheory_T_degenerationValues_int_of_admissibleBase
import Theorems.hex_e9.hex_6c.Thm_GlobalTheory_T_summable_vt_of_int
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_d9.hex_78.Thm_GlobalTheory_UT_CoefBasic_coef_basic
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_17.hex_cb.Thm_GlobalTheory_ValuesExist_exists_integral_values
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.CoordSeries
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.UT GlobalTheory.UT.CoefBasic GlobalTheory.UT.SymFrame GlobalTheory.Ex.GtValues
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] {I : Ideal R} {D : DegData R I} {A : PolAV (Sp (FractionRing R))}
  {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [Algebra (FractionRing R) C]
namespace GlobalTheory.Ex.CoordSeries
theorem _root_.solution [IsLocalRing R] (hL : LL) (hgt : BrGtSt) (hfam : BrFamSt) (hB : AdmBase R I) (hC : CExt R I C)
    {N : NumD C} (ν : NumOf D.toPre C N) {ϑ : Fam D.toPre C 1} {c₀ : C} (hc₀ : c₀ ≠ 0) (hϑ : ν.FamV ϑ (c₀ • N.vth))
    {k : ℕ} (hk : k ≠ 0) (q : N.QT k) : Summable (N.vt q.1.2) := by
  haveI : IsNoetherianRing R := hB.1
  have mem : ∀ x : C, x ∈ (NormedField.valuation (K := C)).valuationSubring ↔ ‖x‖ ≤ 1 := fun x => by
    rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
    exact Iff.rfl
  obtain ⟨N', ν', hν'⟩ := GlobalTheory.ValuesExist.exists_integral_values hL.1 R D.toPre D.psi_even D.tau_bimult C _
    (fun r => (mem _).2 (hC.1 r))
  obtain ⟨Q, hQ⟩ := GlobalTheory.T.degenerationValues_int_of_admissibleBase R I hB D C hC N' ν' ⟨_, mem, hν'⟩
  obtain ⟨p, hp⟩ := ((hgt R D.toPre D.psi_even D.tau_bimult C N ν).2.2.2.2 k).2.1 q
  obtain ⟨q', hq', -⟩ := ((hgt R D.toPre D.psi_even D.tau_bimult C N' ν').2.2.2.2 k).1 p
  obtain ⟨h₁, -, -, -, h₂, -⟩ := hfam R D.toPre D.psi_even D.tau_bimult C N' ν' 1 le_rfl
  obtain ⟨f, hf, -⟩ := h₁ ϑ
  obtain ⟨c', rfl⟩ := h₂ ϑ f hf
  obtain ⟨w, hw⟩ := (coef_basic R D.toPre C 1 p.g).1
  have a₁ : Summable (coef ϑ p.g w ∘ ν'.eX.toEquiv) :=
    ((GlobalTheory.T.summable_vt_of_int C N' Q hQ k hk q').mul_left _).congr fun χ => (coef_theta ν' hf hq'.2 hw χ).symm
  have a₂ := ν.eX.toEquiv.summable_iff.2 (ν'.eX.toEquiv.summable_iff.1 a₁)
  exact (summable_mul_left_iff (mul_ne_zero hc₀ (vF_ne ν w))).1 (a₂.congr fun χ => coef_theta ν hϑ hp.2 hw χ)
end GlobalTheory.Ex.CoordSeries
