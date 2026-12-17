-- Prove2me | solution 1 for GlobalTheory.HodgeGramGen.gram_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:40:12.259267+00:00
-- url     : https://prove2.me/submissions/4ea09a82-471b-4c39-93b1-e606b87b6b7e

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_84.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfConjEqOne
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Definitions.hex_fb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricGramHolomorphicFrameForm
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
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
import Theorems.hex_c0.hex_87.Thm_GlobalTheory_HodgeSmooth_exists_diag_riem
import Theorems.hex_5f.hex_aa.Thm_GlobalTheory_HodgeSmooth_exists_unfWit_inj
import Theorems.hex_63.hex_be.Thm_GlobalTheory_HodgeSmooth_hodgeFrame_comp
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_HodgeSmooth_unfFam_self
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_3d.hex_e3.Thm_GlobalTheory_ShFam_isCombAt_co
import Theorems.hex_07.hex_e6.Thm_GlobalTheory_ShFam_isHodgeFrame_cxFrame
import Theorems.hex_2b.hex_e1.Thm_GlobalTheory_ShFam_x_eq_of_cxPt
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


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
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.LieBase
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.HodgeSmooth
open ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.FramePairGram Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.PointChern
open GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.HodgeGramGen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {σ : c.F →+* ℂ}
namespace GlobalTheory.HodgeGramGen
theorem _root_.solution {U : Formalism.L2.PjFree.Unf Xo c σ (Dw.p + Dw.q)} (hσ : Formalism.L2.PjFree.GoodEmb c σ)
    (hU : Formalism.L2.PjFree.IsUnf U) (k : U.Comp) (x : (U.X k).dom) (hx : IsOrth (U.X k) x.1) (τ : E →+* ℂ) :
    (hodgeMet Z U).gram (cxPt Z (U.un k x)) (cxFrame Z (U.un k x)) τ = ((2 * Real.pi : ℝ) : ℂ) • 1 := by
  classical
  by_cases h0 : Dw.mult τ = 0
  · ext a
    exact (Fin.cast h0 a).elim0
  have h1 : 1 ≤ Dw.p + Dw.q := by
    unfold Datum.mult at h0
    split_ifs at h0 <;> omega
  suffices key : ∀ (V : Formalism.L2.PjFree.Unf Xo c σ (Dw.p + Dw.q)), unfFam U σ = V → ∀ (k : V.Comp)
      (x : (V.X k).dom), IsOrth (V.X k) x.1 →
      (hodgeMet Z U).gram (cxPt Z (V.un k x)) (cxFrame Z (V.un k x)) τ = ((2 * Real.pi : ℝ) : ℂ) • 1 from
    key U (unfFam_self U) k x hx
  rintro V rfl k x hx
  have hU' : Formalism.L2.PjFree.IsUnf (unfFam U σ) := by rw [unfFam_self]; exact hU
  obtain ⟨W, hinj⟩ := exists_unfWit_inj hσ hU' h1
  obtain ⟨d, hd0, hd⟩ := exists_diag_riem hσ hU' W
  have hex : ∃ g, IsHodgeFrame (unfFam U) (cxPt Z ((unfFam U σ).un k x)) g :=
    ⟨_, isHodgeFrame_cxFrame (U := unfFam U) hσ hx⟩
  have hg : (hodgeMet Z U).gram (cxPt Z ((unfFam U σ).un k x)) (cxFrame Z ((unfFam U σ).un k x)) τ =
      ((2 * Real.pi : ℝ) : ℂ) • ((hex.choose.co (cxFrame Z ((unfFam U σ).un k x)) τ)ᴴ *
        hex.choose.co (cxFrame Z ((unfFam U σ).un k x)) τ) := dif_pos hex
  obtain ⟨k₂, x₂, hx₂, hkx, hv⟩ := hodgeFrame_comp hσ hex.choose_spec
  have e : ((unfFam U σ).un k₂ x₂).x = ((unfFam U σ).un k x).x := x_eq_of_cxPt (congrArg Subtype.val hkx)
  have hik : W.ik k₂ = W.ik k := W.F.disj _ _ _ _ (W.period k₂ x₂) (W.period k x)
    ((W.lie k₂ x₂).1.symm.trans (e.trans (W.lie k x).1))
  obtain rfl : k₂ = k := hinj hik
  obtain ⟨-, -, -, -, Hm, -, -, hH⟩ := W.period k₂ x₂
  have hder : ∀ b, IsDerivAt0 (fun w => (W.F.ex (W.ik k₂) (W.Pm k₂ x₂) w).left)
      ((fun b : Fin (Dw.mult τ) => (Pi.single (W.e.symm ⟨τ, b⟩) 1 : Fin W.g → ℂ)) b)
      (((unfFam U σ).un k₂ x₂).u τ b) := fun b => (W.lie k₂ x₂).2 τ b
  have hc1 : ∀ b, IsCombAt ((unfFam U σ).un k₂ x₂).x (((unfFam U σ).un k₂ x₂).u τ)
      (show Fin (Dw.mult τ) → CAt σ from fun b' => (1 : Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) ℂ) b' b)
      (((unfFam U σ).un k₂ x₂).u τ b) := fun b => by
    have := isCombAt_co (Z := Z) (y := (unfFam U σ).un k₂ x₂) (y' := (unfFam U σ).un k₂ x₂) rfl
      (g := cxFrame Z ((unfFam U σ).un k₂ x₂)) (fun _ _ => rfl) τ b
    rwa [EigFrame.co_self] at this
  have hT1 := hd k₂ x₂ hx₂ (W.ik k₂) (W.Pm k₂ x₂) (W.period k₂ x₂) Hm hH (W.lie k₂ x₂).1.symm τ _ _ 1 hder hc1
  have hT2 := hd k₂ x hx (W.ik k₂) (W.Pm k₂ x₂) (W.period k₂ x₂) Hm hH ((W.lie k₂ x₂).1.symm.trans e) τ _ _
    ((cxFrame Z ((unfFam U σ).un k₂ x)).co hex.choose τ) hder
    (fun b => isCombAt_co (Z := Z) e (g := hex.choose) hv τ b)
  set S := (cxFrame Z ((unfFam U σ).un k₂ x)).co hex.choose τ with hS
  have hSS : Sᴴ * S = 1 := by
    have := hT2.symm.trans hT1
    rw [conjTranspose_one, Matrix.one_mul] at this
    exact smul_right_injective _ (hd0 k₂ τ) this
  have hST : S * hex.choose.co (cxFrame Z ((unfFam U σ).un k₂ x)) τ = 1 := by
    rw [hS, EigFrame.co_mul, EigFrame.co_self]
  have hinv : hex.choose.co (cxFrame Z ((unfFam U σ).un k₂ x)) τ = Sᴴ := by
    have h2 : S * Sᴴ = 1 := mul_eq_one_comm.1 hSS
    calc _ = (Sᴴ * S) * hex.choose.co (cxFrame Z ((unfFam U σ).un k₂ x)) τ := by rw [hSS, Matrix.one_mul]
      _ = Sᴴ := by rw [Matrix.mul_assoc, hST, Matrix.mul_one]
  rw [hg, hinv, conjTranspose_conjTranspose, mul_eq_one_comm.1 hSS]
end GlobalTheory.HodgeGramGen
