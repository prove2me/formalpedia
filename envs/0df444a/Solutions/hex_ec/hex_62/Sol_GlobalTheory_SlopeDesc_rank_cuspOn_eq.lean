-- Prove2me | solution 1 for GlobalTheory.SlopeDesc.rank_cuspOn_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:43:45.162138+00:00
-- url     : https://prove2.me/submissions/9cab7b17-f21f-4ab5-b3ef-630f0e2ce385

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d6.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPnormEq
import Definitions.hex_7b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValLeOneOfIsIntegral
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyKeySecOfFamily
import Definitions.hex_57.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactificationChangePreservesAlgebraicValuesStatement
import Definitions.hex_27.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanGeTransferDictionary
import Theorems.hex_4d.hex_12.Thm_GlobalTheory_SlopeDesc_rulBC_mem_cuspOn
import Theorems.hex_64.hex_71.Thm_GlobalTheory_SlopeDesc_exists_coord_cuspOn
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_9c.hex_83.Thm_Formalism_L2_Pj_evalAt_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_1a.hex_ef.Thm_GlobalTheory_AllWt_cuspW_le_secZ
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_48.hex_d1.Thm_GlobalTheory_SW_HeckeId_Hyp_smul_mem
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d7.hex_66.Thm_GlobalTheory_SlopeDesc_eq_zero_of_algClosed
import Theorems.hex_c2.hex_c9.Thm_GlobalTheory_SlopeDesc_evR_coord
import Theorems.hex_1f.hex_00.Thm_GlobalTheory_SlopeDesc_rank_eq_of_coord
import Theorems.hex_bc.hex_2e.Thm_GlobalTheory_SlopeDesc_rulBC_smul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.FieldBC GlobalTheory.FieldBCModel GlobalTheory.FlatLine GlobalTheory.OneMapAll Filter
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.SlopeDesc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c c' : Coeff l} (hle : c.F ≤ c'.F) {r : ℕ}
  {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {U' : ∀ σ : c'.F →+* ℂ, Unf Xo c' σ r} {xr : ℝ}
variable (hU : UnifOf U xr) (hU' : UnifOf U' xr) (hκ : Nonempty (GlobalTheory.ShFam.KeySec Xo c)) (hpq : 1 ≤ Dw.p + Dw.q)
  {G : WTZ E} (hG : Decr Dw G) {Z : Comp Xo c} {Z' : Comp Xo c'} (hZ : rulBC hle (idem Z) = idem Z')
  {d N : ℕ} {b bs : Fin d → c'.F} (hN : N ≠ 0) (hd : IsDual hle N b bs)
  (hb : ∀ (e : Ix Dw → ℤ), ∀ f' ∈ AllWt.secZ Xo c' e, ∃ fs : Fin d → Rul Xo c, (∀ j, fs j ∈ AllWt.secZ Xo c e) ∧
    f' = ∑ j, b j • rulBC hle (fs j))
include hU hU' hκ hpq hG hZ hN hd hb
namespace GlobalTheory.SlopeDesc
theorem _root_.solution (hs : ∀ x : c'.F, ∃ a : Fin d → c.F, x = ∑ j, incF c c' hle (a j) * b j) :
    Module.rank c'.F (cuspOn U' Z' G) = Module.rank c.F (cuspOn U Z G) := by
  let φ : cuspOn U Z G →ₛₗ[incF c c' hle] cuspOn U' Z' G :=
    { toFun := fun f => ⟨rulBC hle f, rulBC_mem_cuspOn hle hU hU' hκ hpq hG hZ f.2⟩
      map_add' := fun f g => Subtype.ext ((rulHom hle).map_add (f : Rul Xo c) (g : Rul Xo c))
      map_smul' := fun a f => Subtype.ext (rulBC_smul hle a (f : Rul Xo c)) }
  have e : ∀ g : Fin d → cuspOn U Z G, ((∑ j, b j • φ (g j) : cuspOn U' Z' G) : Rul Xo c') =
      ∑ j, b j • rulBC hle (g j) := fun g => Submodule.coe_sum _ _ _
  refine rank_eq_of_coord _ φ b hs (fun v' => ?_) fun g h0 j => ?_
  · obtain ⟨g, hg⟩ := exists_coord_cuspOn hle hU hU' hκ hpq hG hZ hN hd hb v'.2
    exact ⟨g, Subtype.ext (hg.trans (e g).symm)⟩
  · have h1 := fun j => cuspW_le_secZ G (g j).2.1
    have h2 : (N : c.F) • (g j : Rul Xo c) = 0 := eq_zero_of_algClosed (Submodule.smul_mem _ _ (h1 j)) fun Ω _ _ _ y => by
      obtain ⟨n, s, hs, h⟩ := hd Ω
      rw [evR_coord hle hs h (fun j => (h1 j).1) j, ← e, h0]
      refine Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
      letI := (s k).toAlgebra
      exact evalAt_zero _ _ _
    have h3 : (g j : Rul Xo c) = 0 := by
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 hN : (N : c.F) ≠ 0) (g j : Rul Xo c), h2, smul_zero]
    exact Subtype.ext h3
end GlobalTheory.SlopeDesc
