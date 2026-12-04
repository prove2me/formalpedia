-- Prove2me | solution 1 for GlobalTheory.UnitTheta.closure_unit_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:17:52.347898+00:00
-- url     : https://prove2.me/submissions/1bc13d68-290c-4870-bc44-db0cbbff0c9f

import Mathlib
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantBoundedByShortestVectorStatement
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPrimitiveScalingStatement
import Definitions.hex_f6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGeneratorStatement
import Definitions.hex_c5.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionOfBaseProductSectionStatement
import Definitions.hex_28.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMemNonzeroLocusFibreOfSecBasisStatement
import Definitions.hex_d5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSectionNonzeroLocusSpecialFibreIffStatement
import Definitions.hex_73.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGoodTorsionTranslateOfSectionStatement
import Definitions.hex_f2.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecialFibreProjectionAbelianPartStatement
import Definitions.hex_55.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PointDescendsToValuationRingStatement
import Definitions.hex_0c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionLiftSpecialFibreOfGenericRationalStatement
import Definitions.hex_62.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaModelTorsionRationalOverFractionFieldStatement
import Definitions.hex_0f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLabelOfPowEqOneStatement
import Definitions.hex_d3.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointExtendsTorsionPointMulStatement
import Definitions.hex_22.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureEqKerOfMeetsTorsionCosetsStatement
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsion
import Theorems.hex_e2.hex_60.Thm_GlobalTheory_UnitTheta_eq_zero_of_nonpos
import Theorems.hex_4e.hex_91.Thm_GlobalTheory_UnitTheta_exists_bound
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_81.hex_81.Thm_GlobalTheory_T_thetaConstant_bounded_by_shortestVector
import Theorems.hex_70.hex_b1.Thm_P2M_GlobalTheory_T_closure_eq_ker_of_meets_torsion_cosets__26d169d23094
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnitTheta
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {p : ℕ} [Fact p.Prime]
  {y₀ : S.R →+* PadicAlgCl p}
namespace GlobalTheory.UnitTheta
theorem _root_.solution : Laws → Laws2 → UTorsSt → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (p : ℕ) [Fact p.Prime] (y₀ : S.R →+* PadicAlgCl p) (u : ρ.UTest p y₀) (l : u.Lab), (∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1) → (0 < S.delta y₀ ∧ AddSubgroup.closure {x | ‖y₀ ⟨S.th x, S.th_mem x⟩‖ = S.delta y₀} = l.yy.ker) := by
  intro hL hL₂ hT o Ω _ _ _ _ S ρ p _ y₀ u l hy
  obtain ⟨j, hj, hr⟩ := ρ.r_eq
  have hM : S.r * S.N = ρ.n ^ (j + ρ.k * 2) := by rw [hr, ρ.N_eq, pow_add, pow_mul]
  have hJ : 2 ≤ j + ρ.k * 2 := by have := ρ.two_le; omega
  have : NeZero (S.r * S.N) := ⟨by rw [hM]; exact pow_ne_zero _ ρ.n_prime.ne_zero⟩
  obtain ⟨c, hc, H⟩ := exists_bound hL hL₂ u hy ρ.n_prime.two_le (by rw [hM]; exact dvd_pow_self _ (by omega))
  have hle : ∀ x, ‖y₀ ⟨S.th x, S.th_mem x⟩‖ ≤ S.delta y₀ := fun x =>
    le_ciSup (f := fun x => ‖y₀ ⟨S.th x, S.th_mem x⟩‖) (Set.finite_range _).bddAbove x
  obtain ⟨x₀, hx₀⟩ : ∃ x, ‖y₀ ⟨S.th x, S.th_mem x⟩‖ = S.delta y₀ :=
    exists_eq_ciSup_of_finite (f := fun x => ‖y₀ ⟨S.th x, S.th_mem x⟩‖)
  have hcδ : c ≤ S.delta y₀ := by
    obtain ⟨b, -, hb⟩ := (H 0 ((l.ker_iff 0).1 (zero_mem _))).2
    exact hb ▸ hle _
  have hδ := hc.trans_le hcδ
  have hsub : {x | ‖y₀ ⟨S.th x, S.th_mem x⟩‖ = S.delta y₀} ⊆ l.yy.ker := fun x hx => by
    have hx : ‖y₀ ⟨S.th x, S.th_mem x⟩‖ = S.delta y₀ := hx
    obtain ⟨w, hw, hw'⟩ := GlobalTheory.T.thetaConstant_bounded_by_shortestVector hL hL₂ hT o Ω S ρ p y₀ u l hy x (norm_pos_iff.1 (hx ▸ hδ))
    rw [hx, le_mul_iff_one_le_right hδ, Real.one_le_exp_iff, neg_nonneg] at hw'
    have hpos : (0 : ℝ) < ((S.r * S.N : ℕ) : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos _)) 2
    have hq : l.q w ≤ 0 := not_lt.1 fun h => (div_pos h hpos).not_ge hw'
    obtain rfl := eq_zero_of_nonpos l.q l.pos hq
    exact hw
  have hδc : S.delta y₀ = c := le_antisymm (hx₀ ▸ (H x₀ ((l.ker_iff x₀).1 (hsub hx₀))).1) hcδ
  refine ⟨hδ, GlobalTheory.T.closure_eq_ker_of_meets_torsion_cosets' _ _ ρ.n _ _ ρ.n_prime.ne_zero hJ hM l.yy l.yy_onto _ hsub fun a ha => ?_⟩
  obtain ⟨b, hb, hb'⟩ := (H a ((l.ker_iff a).1 ha)).2
  exact ⟨b, hb, hb'.trans hδc.symm⟩
end GlobalTheory.UnitTheta
