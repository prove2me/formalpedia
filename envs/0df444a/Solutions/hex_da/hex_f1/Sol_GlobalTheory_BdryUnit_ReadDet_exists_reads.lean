-- Prove2me | solution 1 for GlobalTheory.BdryUnit.ReadDet.exists_reads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:30:07.68951+00:00
-- url     : https://prove2.me/submissions/99864387-dd13-4802-b84e-a03ef5a7241b

import Mathlib
import Definitions.hex_34.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadsZero
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_70.hex_de.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsHorizontalGeneratorOfCharts_f0ad16e2bc421ec8
import Definitions.hex_25.hex_47.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactification_bcf75bfa1b1cbe2d
import Definitions.hex_17.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeterminantSectionRule
import Definitions.hex_ac.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactificationOpenOfClosed
import Definitions.hex_1a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FlatSectionAndDegree
import Definitions.hex_a5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramePointCombinationMatrix
import Definitions.hex_7a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatWeightRuleReadsNonvanishingDetSection
import Theorems.hex_e5.hex_ef.Thm_GlobalTheory_BdryUnit_ReadDet_val_map
import Theorems.hex_37.hex_08.Thm_GlobalTheory_BdryUnit_ReadDet_val_bor
import Theorems.hex_a1.hex_f8.Thm_GlobalTheory_BdryUnit_ReadDet_val_eq
import Theorems.hex_50.hex_51.Thm_GlobalTheory_BdryUnit_ReadDet_exists_inv
import Theorems.hex_b0.hex_49.Thm_GlobalTheory_BdryUnit_ReadDet_inv_mem
import Theorems.hex_fe.hex_6d.Thm_Formalism_L2_Host_HChar_val_eq
import Theorems.hex_af.hex_3a.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_idem
import Theorems.hex_b0.hex_31.Thm_Formalism_L2_Pj_CompSplitPfB_cspB_idem_spec
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b5.hex_5f.Thm_Formalism_L2_Pj_evalAt_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_11.hex_78.Thm_GlobalTheory_AllWt_mul_mem_secZ
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_8f.hex_8d.Thm_GlobalTheory_Cris_SqExt_val_map
import Theorems.hex_8e.hex_57.Thm_GlobalTheory_FamIntAt_exists_inv
import Theorems.hex_8f.hex_23.Thm_GlobalTheory_FlatRow_isOpen_compactification
import Theorems.hex_a9.hex_d5.Thm_GlobalTheory_FormalValue_HasCoords_val_eq
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_31.hex_1a.Thm_GlobalTheory_GeneratorLaw_exists_inv
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_92.hex_9a.Thm_GlobalTheory_HeckeTate_IsPart_exists_inv
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_27.hex_82.Thm_GlobalTheory_OneBasis_ShortSum_val_eq
import Theorems.hex_bd.hex_0a.Thm_GlobalTheory_ProjVar_Var_HasVal_val_eq
import Theorems.hex_80.hex_34.Thm_GlobalTheory_Published_GaussBonnet_IsOrthFrame_exists_inv
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_2e.hex_d1.Thm_GlobalTheory_SS_MaxTorus_exists_inv
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_SS_Translates_val_eq
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_7c.hex_86.Thm_GlobalTheory_SimAlg_exists_inv
import Theorems.hex_44.hex_3f.Thm_GlobalTheory_SimLift_exists_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_55.hex_30.Thm_GlobalTheory_ThetaAct_exists_inv
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_08.hex_97.Thm_GlobalTheory_UU_ExpTotal_exists_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ae.hex_55.Thm_GlobalTheory_UnRep_ReflGen_exists_inv
import Theorems.hex_73.hex_07.Thm_GlobalTheory_ZH_MinorBundle_exists_inv
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_44.hex_17.Thm_ReciprocityTheory_AnForm_R_WData_isEmbedding
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatRow GlobalTheory.DetExtendZero GlobalTheory.ShFam GlobalTheory.LieMet GlobalTheory.FramePairGram GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.BdryUnit GlobalTheory.BdryUnit.ReadDet
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)}
namespace GlobalTheory.BdryUnit.ReadDet
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E)
    (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (Y : Model Xo c (RingHom.id c.F)) (Z : Comp Xo c)
    (V : (Xo.XF c).Opens) (τ : Psi H) (sig : GlobalTheory.IndefiniteRowSideFullHecke.FramedFlatCoordinates.Rule Y V τ.1), (V : Set (Xo.XF c)) = Z →
    sig ∈ GlobalTheory.IndefiniteRowSideFullHecke.FramedFlatCoordinates.sections Y V τ.1 → GlobalTheory.IndefiniteRowSideFullHecke.FramedFlatCoordinates.VanishesNowhere sig →
    ∃ f g : Rul Xo c, f ∈ secZ Xo c (exOf Dw (flatWt Dw τ) 0) ∧ g ∈ secZ Xo c (-exOf Dw (flatWt Dw τ) 0) ∧
      idem Z * f = f ∧ idem Z * g = g ∧ f * g = idem Z ∧ Reads Y V τ sig f := by
  intro E _ _ _ H Dw l Xo c Y Z V τ sig hV hs hv
  have hc : IsClosed (V : Set (Xo.XF c)) := hV ▸ isClosed_of_mem_irreducibleComponents _ Z.2
  have hU := isOpen_compactification E H Dw l Xo c Y V hc
  let f₀ : Rul Xo c := fun p y => val sig y
  have hf₀ : f₀ ∈ secZ Xo c (exOf Dw (flatWt Dw τ) 0) :=
    ⟨fun p q φ y z h => val_map hU hs h, fun p t y y' h => val_bor hU hs h⟩
  have hf : idem Z * f₀ ∈ secZ Xo c (exOf Dw (flatWt Dw τ) 0) := by
    have := mul_mem_secZ (idem_mem_secZ Z) hf₀
    rwa [zero_add] at this
  have hZ : IsClopen (Z : Set (Xo.XF c)) := hV ▸ ⟨hc, V.2⟩
  have hinv : ∀ (p : TRing c.F) (y : FrPt Xo c p.R), ∃ s, idem Z p y * val sig y * s = idem Z p y := fun p y =>
    exists_inv hU hs hv y (CompSplitPfB.cspB_idem_idem _ hZ _ _) fun q hq =>
      hV ▸ (CompSplitPfB.cspB_idem_spec _ hZ _ _ q).1 hq
  choose g₀ hg₀ using hinv
  have e₀ : idem Z * f₀ * (g₀ : Rul Xo c) = idem Z := funext fun p => funext fun y => hg₀ p y
  have e₁ : idem Z * (idem Z * g₀) = idem Z * g₀ := by rw [← mul_assoc, idem_mul_idem]
  have e₂ : idem Z * f₀ * (idem Z * g₀) = idem Z := by
    rw [mul_left_comm, e₀, idem_mul_idem]
  refine ⟨idem Z * f₀, idem Z * g₀, hf, inv_mem hf e₁ e₂, by rw [← mul_assoc, idem_mul_idem], e₁, e₂, ?_⟩
  intro S _ _ y ht a ha
  have hon : LiesOn Z y := fun s => by
    have h1 := a.x_mem ⟨s, rfl⟩
    rw [ha.1, Scheme.Hom.comp_apply] at h1
    haveI := Y.jQ_open
    have h2 := Y.jQ.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image (V : Set (Xo.XF c))
    rw [hc.closure_eq] at h2
    rw [← hV, h2]
    exact h1
  have h3 : evR Xo c f₀ y = val sig y :=
    (dif_pos ht).trans (val_map hU hs ht.choose_spec.choose_spec.choose_spec).symm
  have h4 := evalAt_mul (K := c.F) (fun S _ _ => FrPt Xo c S) (fun φ y z => FrMap φ y z) (idem Z) f₀ y
  exact h4.trans ((congrArg₂ (· * ·) (evR_idem hon ht) h3).trans ((one_mul _).trans (val_eq hU hs ha)))
end GlobalTheory.BdryUnit.ReadDet
