-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.CoverOfPf.rho_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:55:42.831116+00:00
-- url     : https://prove2.me/submissions/69283ca7-f46c-4bb1-ab4c-60f9cc87e12d

import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CoverOf
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GaloisActionWeightSpectralE1Apply
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_72.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmegaPullId
import Definitions.hex_0c.hex_4a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CoverOfPf
import Theorems.hex_54.hex_1f.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_CoverOfPf_toMatrix_map
import Theorems.hex_c8.hex_94.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_CoverOfPf_etPull_etAct
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_49.hex_a4.Thm_GroundTheory_LocalField_WeilGroup_ext
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalV GlobalTheory.HTLink GlobalTheory.HodgeCoh GlobalTheory.EtC GlobalTheory.Pst
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8 PositivityTheory.AutomorphicGaloisHodgeTate.G8.CoverOfPf
variable {l : ℕ} [Fact l.Prime] {K : FinExt l}
variable {A A' X X' : Scheme.{0}} {qA : A ⟶ Sp ↥K.1} {qA' : A' ⟶ Sp ↥K.1} {q : X ⟶ Sp ↥K.1} {q' : X' ⟶ Sp ↥K.1}
  {n : ℕ} (F : Frame (K := K) qA n) (F' : Frame (K := K) qA' n) (e : A ≅ X) (he : e.hom ≫ q = qA)
  (e' : A' ≅ X') (he' : e'.hom ≫ q' = qA') {f : X' ⟶ X} (hf : f ≫ q = q') {f₀ : A' ⟶ A} (hf₀ : f₀ ≫ qA = qA')
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8.CoverOfPf
theorem _root_.solution (σ : ↥(GK K)) : (trFrame F e he).rho σ = F.rho σ := by
  have key : (etEquiv e he n).toLinearMap ∘ₗ etAct q n σ ∘ₗ (etEquiv e he n).symm.toLinearMap = etAct qA n σ := by
    refine LinearMap.ext fun x => ?_
    change etPull he n (etAct q n σ ((etEquiv e he n).symm x)) = etAct qA n σ x
    rw [etPull_etAct]
    exact congrArg _ ((etEquiv e he n).apply_symm_apply x)
  change (LinearMap.toMatrix (F.b.map (etEquiv e he n).symm) (F.b.map (etEquiv e he n).symm) (etAct q n σ)).map
      (algebraMap ℚ_[l] ℂ_[l]) = (LinearMap.toMatrix F.b F.b (etAct qA n σ)).map (algebraMap ℚ_[l] ℂ_[l])
  rw [toMatrix_map, LinearEquiv.symm_symm, key]
end PositivityTheory.AutomorphicGaloisHodgeTate.G8.CoverOfPf
