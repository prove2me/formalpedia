-- Prove2me | solution 1 for GlobalTheory.ZH.exists_model_semiAbelian_of_geo
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:21:42.803792+00:00
-- url     : https://prove2.me/submissions/d9069584-5f24-4d67-83d9-d65f3a70eea4

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemHasTestsOfRealPointStatement
import Definitions.hex_e8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdmissibleAffineModelDividingTuple
import Definitions.hex_a8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOnAdmissibleModel
import Definitions.hex_c4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSumDivThetaConstDotProductMem
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelOfGeometricHalf
import Theorems.hex_6d.hex_96.Thm_GlobalTheory_T_thetaSystem_hasTests_of_real_point
import Theorems.hex_b5.hex_2b.Thm_GlobalTheory_ZH_DualSection_ff_div_th_mul_dotProduct_mem
import Theorems.hex_4f.hex_c6.Thm_GlobalTheory_ZH_FF_TT_ne_zero
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_ZH_GlobalGen_exists_global_generators
import Theorems.hex_2c.hex_c1.Thm_GlobalTheory_ZH_ThetaSys_mem_supI_iff_and_HH_eq_ker
import Theorems.hex_16.hex_ed.Thm_GlobalTheory_ZH_classical_points_and_local_regularity
import Theorems.hex_db.hex_6c.Thm_GlobalTheory_ZH_exists_admissible_affine_model_dividing_tuple
import Theorems.hex_eb.hex_cd.Thm_GlobalTheory_ZH_exists_at_test_of_cen
import Theorems.hex_c1.hex_93.Thm_GlobalTheory_ZH_exists_isEE_of_adm
import Theorems.hex_cf.hex_99.Thm_GlobalTheory_ZH_isoFree_TT_and_supI_specializes
import Theorems.hex_27.hex_18.Thm_GlobalTheory_ZH_test_weights
import Theorems.hex_01.hex_b9.Thm_GlobalTheory_norm_val_FF_eq_of_div
import Theorems.hex_1d.hex_5a.Thm_GlobalTheory_thetaSys_norm_FF_le_exp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.ZH
theorem solution :
    GlobalTheory.Published.SemistableReductionSt → ThmUSt → Laws → Laws2 → UTorsSt → ZHGeoSt → ZHSt := by
  intro hN hU hL hL2 hTors hGeo o Ω _ _ _ hb S ρ hBig J₀ _ t₀ ht hfin
  have hT : S.HasTests := (GlobalTheory.T.thetaSystem_hasTests_of_real_point hN hU hL hL2 hTors o Ω S ρ).1
  obtain ⟨M, U₀, hA, -, hD⟩ := @GlobalTheory.ZH.exists_admissible_affine_model_dividing_tuple o Ω _ _ _ _ S J₀ _ t₀ ht hfin
  obtain ⟨EE, hEE, hE⟩ := @GlobalTheory.ZH.exists_isEE_of_adm o Ω _ _ _ _ S M U₀ hT hA
  have hO : S.Over₀ M U₀ := hA.1
  haveI := hb.ft
  haveI := hb.char
  have hll := @GlobalTheory.ZH.classical_points_and_local_regularity o Ω _ _ _ _ _ M U₀ hO.normal
  have hte := @GlobalTheory.ZH.exists_at_test_of_cen o Ω _ _ _ _ S M U₀ hT hO
  have hwt := @GlobalTheory.ZH.test_weights o Ω _ _ _ _ S
  have h0a := @GlobalTheory.ZH.ThetaSys.mem_supI_iff_and_HH_eq_ker o Ω _ _ _ _ S M U₀ hO
  have h0b := @GlobalTheory.ZH.isoFree_TT_and_supI_specializes o Ω _ _ _ _ S M U₀ hO hll hte h0a
  have h11 := @GlobalTheory.thetaSys_norm_FF_le_exp o Ω _ _ _ _ S hwt
  have h12 := @GlobalTheory.norm_val_FF_eq_of_div o Ω _ _ _ _ S M U₀ hO h0a h11 hte
  have hne := @GlobalTheory.ZH.FF_TT_ne_zero o Ω _ _ _ _ S M U₀ hO hll hte h0a h0b hwt
  have hsec := @GlobalTheory.ZH.DualSection.ff_div_th_mul_dotProduct_mem o Ω _ _ _ _ S M U₀ EE hA hll hte h0a h0b hwt h11 h12 hne hE
  obtain ⟨n, a, GG, hGG⟩ := @GlobalTheory.ZH.GlobalGen.exists_global_generators o Ω _ _ _ _ S M U₀ EE hA hll.2 h0b hne hE hsec
  exact ⟨M, U₀, EE, hO, hD, hEE, hGeo o Ω S ρ hBig M U₀ EE hO hEE ⟨n, a, fun k j => (GG k j : Ω), hGG⟩⟩
