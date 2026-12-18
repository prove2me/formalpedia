-- Prove2me | solution 1 for GlobalTheory.UChartSmooth.smooth_and_snc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:33:58.479495+00:00
-- url     : https://prove2.me/submissions/18902b25-b156-4214-af47-218149f533d4

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_3d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegResidueFieldOfIsOpenImmersion
import Definitions.hex_5a.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfIsEtaleCompletion
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_3d.hex_06.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularSmooth
import Definitions.hex_b6.hex_fb.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsC
import Definitions.hex_13.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncAtOfStalkIdEqSpanProdStatement
import Definitions.hex_26.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictNormalCrossingsDescentEtaleCompletionStatement
import Definitions.hex_20.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryBranchesDistinctPrimesToricChartStatement
import Definitions.hex_f8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalCompactificationSmoothSncBoundary
import Theorems.hex_1b.hex_8b.Thm_GlobalTheory_UChartSmooth_locallyOfFiniteType
import Theorems.hex_45.hex_21.Thm_GlobalTheory_UChartSmooth_isRegularLocalRing_stalk
import Theorems.hex_5f.hex_c9.Thm_GlobalTheory_UChartSmooth_smooth
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9c.hex_38.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_CIndBCNab_hid
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_AbLocusSmooth_smooth
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_dd.hex_7b.Thm_GlobalTheory_IsAffineQuotient_locallyOfFiniteType
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_27.hex_23.Thm_GlobalTheory_Retract_locallyOfFiniteType
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_e0.hex_13.Thm_GlobalTheory_Serre_IsTensor_locallyOfFiniteType
import Theorems.hex_44.hex_33.Thm_GlobalTheory_T_boundaryBranches_distinct_primes_toricChart
import Theorems.hex_c4.hex_f2.Thm_GlobalTheory_T_sncAt_of_stalkId_eq_span_prod_of_isRegularLocalRing
import Theorems.hex_52.hex_f8.Thm_GlobalTheory_T_strictNormalCrossings_descent_etale_completion
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_eb.hex_25.Thm_ReciprocityTheory_AnForm_R_sncAt_of_not_mem
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UChartSmooth
namespace GlobalTheory.UChartSmooth
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} (Xo : Moduli Dw l) (c : Coeff l) (φ : InvFun (𝓞 E)), 1 ≤ Dw.p + Dw.q → IsPolFan H.bar (min Dw.p Dw.q) φ → NoSelfInt H.bar (min Dw.p Dw.q) φ → ∀ {Z : Scheme.{0}} (zs : Z ⟶ Sp c.F) (i : Xo.XF c ⟶ Z) (OZ : LB Z) (N d : ℕ) (J : Z.IdealSheafData) {S : Scheme.{0}} (π : S ⟶ Z) (j : Xo.XF c ⟶ S) [IsOpenImmersion j] (BD : EffCartierData S), GlobalTheory.UPoinc.UPoinOnX Xo c φ zs i OZ N d J π j BD → SepB Xo c φ j → (∀ x : S, x ∉ Set.range j → UPre Xo c φ j BD d x) → SmoothOfRelativeDimension Dw.dim (π ≫ zs) ∧ FinalTheorems.Snc (Scheme.IdealSheafData.vanishingIdeal j.opensRange.compl) := by
  intro E _ _ _ H Dw l Xo c φ hpq hfan hno Z zs i OZ N d J S π j _ BD h hsep hU
  refine ⟨smooth h hU, ?_⟩
  haveI := locallyOfFiniteType h
  haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (π ≫ zs)
  intro x
  by_cases hx : x ∈ Set.range j
  · refine sncAt_of_not_mem _ x ?_ (isRegularLocalRing_stalk h hU x)
    intro hc
    exact hc hx
  · obtain ⟨k, _, m, e, C, ξ, a, hT, hy, rfl, hE, hid, hrange, -⟩ := hU x hx
    have hs' := GlobalTheory.T.boundaryBranches_distinct_primes_toricChart Xo c φ hpq hfan hno zs i OZ N d J π j BD h hsep hU k m e C ξ hT hy hx hE hid hrange
    obtain ⟨hm, hs, -⟩ := hT
    have hprod : ∏ i, C.s i = ∏ i : Fin m, bdParam k m e i :=
      Fintype.prod_equiv (finCongr hm) (fun i => C.s i) (fun i => bdParam k m e i) (fun i => by rw [hs i]; rfl)
    rw [hprod] at hid
    obtain ⟨n, r, T, hr, hD⟩ := GlobalTheory.T.strictNormalCrossings_descent_etale_completion _ k m e _ _ hE hid hs'
    exact GlobalTheory.T.sncAt_of_stalkId_eq_span_prod_of_isRegularLocalRing S _ _ (isRegularLocalRing_stalk h hU _) n r T hr hD
end GlobalTheory.UChartSmooth
