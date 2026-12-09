-- Prove2me | solution 1 for GlobalTheory.ThetaConst.exists_gen_val_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-09T18:42:35.982556+00:00
-- url     : https://prove2.me/submissions/9251c63b-3e41-4d68-b8f2-58cb8a379421

import Mathlib
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_07.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLevGrpAndSpan
import Definitions.hex_07.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsEtaRuleExistsUniqueMemSec
import Definitions.hex_ca.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShiftNullValNeZero
import Definitions.hex_c0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfEvalGridEqZeroOfTotalDegreeLe
import Definitions.hex_9b.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsTauZeroNonzeroAll
import Theorems.hex_4b.hex_46.Thm_GlobalTheory_ThetaConst_tauValAt_self
import Theorems.hex_7e.hex_d4.Thm_GlobalTheory_ThetaConst_TauValAt_map_eq
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_d4.hex_b2.Thm_GlobalTheory_EtaForm_existsUnique_nullVal
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d0.hex_be.Thm_GlobalTheory_FramedBaseChange_exists_frMap
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_e2.hex_29.Thm_GlobalTheory_MatchRigid_map_eq
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_f0.hex_e5.Thm_GlobalTheory_ThetaConst_exists_isLevOf_geometric
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fc.hex_74.Thm_GlobalTheory_TorusQuotientLift_Graded_map_eq
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_a1.hex_4a.Thm_GlobalTheory_exists_shift_nullVal_ne_zero
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory GlobalTheory.ThetaConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
open GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.ShFam GlobalTheory.CompHt
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}
namespace GlobalTheory.ThetaConst
theorem _root_.solution {R : ℕ} (hR : Odd R) (h1 : 1 < R) (hM : R ^ 4 ∣ l.M) {n : ℕ} (x₀ : Fin n → Dw.La)
    {K : Type} [Field K] [Algebra c.F K] (y : FrPt Xo c K) :
    ∃ u : Fin n → LatMod Dw R, ∀ v, TauValAt Xo c R (fun _ : Unit => 1) (fun _ => shiftFam R x₀ u) y v → v ≠ 0 := by
  let φ : K →ₐ[c.F] AlgebraicClosure K := IsScalarTower.toAlgHom c.F K _
  obtain ⟨z, hz⟩ := FramedBaseChange.exists_frMap GlobalTheory.firstFiveLaws.1 E H Dw l Xo c K _ φ y
  obtain ⟨ev, hev⟩ := exists_isLevOf_geometric Xo c hM z.x
  choose w hw using fun q => (existsUnique_nullVal GlobalTheory.firstFiveLaws.1 hR hev.2.1 q).exists
  obtain ⟨u, hu⟩ := GlobalTheory.exists_shift_nullVal_ne_zero GlobalTheory.firstFiveLaws.1 E H Dw l Xo c R hR h1 _ z ev w hev.2.1 hw n x₀
    (LinearEquiv.refl _ _)
  refine ⟨u, fun v hv h0 => ?_⟩
  have := TauValAt.map_eq hR φ hz hv (tauValAt_self hev hw)
  rw [h0, map_zero, tauExpr, Fintype.sum_unique, Int.cast_one, _root_.one_mul] at this
  exact Finset.prod_ne_zero_iff.2 (fun b _ => hu b) this.symm
end GlobalTheory.ThetaConst
