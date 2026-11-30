-- Prove2me | solution 1 for GlobalTheory.ZH.MinorModel.exists_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:33:58.843008+00:00
-- url     : https://prove2.me/submissions/ace25b70-f618-4341-aeb3-e602cdd00466

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_71.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointsRegular
import Definitions.hex_e1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulIsIntegralChart
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIntegrallyClosedStalkOfRingOn
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoMorphismRestrictOfLocalDominantSections
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_4d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAtTestOfCen
import Definitions.hex_45.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSupIIffAndHHEqKer
import Definitions.hex_06.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FFTTNeZero
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_22.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemNormWeightSumLeExpOfTestStatement
import Definitions.hex_f5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsoFreeOrthogonalSupportAndSupISpecializesStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdmissibleAffineModelDividingTupleStatement
import Definitions.hex_44.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormDividingWeightSumEqOfModelPointStatement
import Definitions.hex_72.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOnAdmissibleModelStatement
import Definitions.hex_1d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSumDivThetaConstDotProductMemStatement
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDualBundleGeneratorsAllThetaTestsStatement
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
import Definitions.hex_51.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MaximalMinorsRegularAndUnitIffToric
import Definitions.hex_49.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalModelThetaTupleMaximalMinors
import Theorems.hex_57.hex_fd.Thm_GlobalTheory_ZH_MinorModel_finite_closure_prod
import Theorems.hex_11.hex_50.Thm_GlobalTheory_T_exists_bundle_on_admissible_model
import Theorems.hex_29.hex_17.Thm_GlobalTheory_T_exists_dualBundle_generators_all_thetaTests
import Theorems.hex_45.hex_ef.Thm_GlobalTheory_T_isoFree_orthogonal_support_and_supI_specializes
import Theorems.hex_ed.hex_1e.Thm_GlobalTheory_T_norm_dividing_weightSum_eq_of_model_point
import Theorems.hex_98.hex_93.Thm_GlobalTheory_T_thetaSystem_norm_weightSum_le_exp_of_test
import Theorems.hex_cb.hex_17.Thm_GlobalTheory_T_weightSum_div_thetaConst_dotProduct_mem
import Theorems.hex_4f.hex_c6.Thm_GlobalTheory_ZH_FF_TT_ne_zero
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_ZH_GlobalGen_exists_global_generators
import Theorems.hex_bf.hex_c0.Thm_GlobalTheory_ZH_MinorModel_classical_points_regular
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_2c.hex_c1.Thm_GlobalTheory_ZH_ThetaSys_mem_supI_iff_and_HH_eq_ker
import Theorems.hex_eb.hex_cd.Thm_GlobalTheory_ZH_exists_at_test_of_cen
import Theorems.hex_27.hex_18.Thm_GlobalTheory_ZH_test_weights
import Theorems.hex_f3.hex_6b.Thm_P2M_GlobalTheory_T_exists_admissible_affine_model_dividing_tuple__f3df379b4b6b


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
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable (S : ThetaSys o Ω)
namespace GlobalTheory.ZH.MinorModel
theorem _root_.solution [ArithBase o Ω] (hT : S.HasTests)
    (hfin : Module.Finite (Subfield.closure (Set.range (algebraMap o Ω) ∪ {x | ∃ i j, x = S.th j / S.th i})) Ω) :
    ∃ (n a : ℕ) (R' : Subalgebra o Ω) (hR : S.R ≤ R') (GG : Fin n → S.J → R'), R'.FG ∧
      ∀ (p : ℕ) [Fact p.Prime] (y' : R' →+* PadicAlgCl p) (τ : S.Test p (y'.comp (Subalgebra.inclusion hR).toRingHom)),
        (∀ b : o, ‖y' (algebraMap o R' b)‖ ≤ 1) → ∀ w : S.J → PadicAlgCl p,
        w ∈ Submodule.span (OO p) (Set.range fun k j => y' (GG k j)) ↔ ∀ v ∈ τ.E, ‖w ⬝ᵥ v‖ ≤ τ.δ ^ a := by
  haveI := ArithBase.ft (o := o) (Ω := Ω)
  haveI := ArithBase.char (o := o) (Ω := Ω)
  obtain ⟨M, U, hadm, haff, -⟩ := GlobalTheory.T.exists_admissible_affine_model_dividing_tuple' o Ω S Unit (fun _ => 1) ⟨(), one_ne_zero⟩
    (finite_closure_prod (o := o) S.th (fun _ : Unit => 1) ⟨(), one_ne_zero⟩ hfin)
  have ll := classical_points_regular o Ω M U hadm.1.normal
  have te := exists_at_test_of_cen o Ω S M U hT hadm.1
  have s0a := ThetaSys.mem_supI_iff_and_HH_eq_ker o Ω S M U hadm.1
  have s0b := GlobalTheory.T.isoFree_orthogonal_support_and_supI_specializes o Ω S M U hadm.1 ll te s0a
  have wt := test_weights o Ω S
  have s11 := GlobalTheory.T.thetaSystem_norm_weightSum_le_exp_of_test o Ω S wt
  have s12 := GlobalTheory.T.norm_dividing_weightSum_eq_of_model_point o Ω S M U hadm.1 s0a s11 te
  have sne := FF_TT_ne_zero o Ω S M U hadm.1 ll te s0a s0b wt
  obtain ⟨EE, hEE, hcl⟩ := GlobalTheory.T.exists_bundle_on_admissible_model o Ω S M U hT hadm
  have sec := GlobalTheory.T.weightSum_div_thetaConst_dotProduct_mem o Ω S M U EE hadm ll te s0a s0b wt s11 s12 sne hcl
  obtain ⟨n, a, GG₀, hG⟩ := GlobalGen.exists_global_generators o Ω S M U EE hadm ll.2 s0b sne hcl sec
  obtain ⟨R', hR, GG, hfg, -, h⟩ := GlobalTheory.T.exists_dualBundle_generators_all_thetaTests o Ω S M U EE n a GG₀ hadm.1 haff s0a hEE hG
  exact ⟨n, a, R', hR, GG, hfg, h⟩
end GlobalTheory.ZH.MinorModel
