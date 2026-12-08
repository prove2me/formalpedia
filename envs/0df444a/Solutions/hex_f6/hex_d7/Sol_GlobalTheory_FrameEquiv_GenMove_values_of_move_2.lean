-- Prove2me | solution 2 for GlobalTheory.FrameEquiv.GenMove.values_of_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:15:03.454204+00:00
-- url     : https://prove2.me/submissions/75323d1b-44f5-483f-b151-8db8bea18a72

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_59.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushFrame
import Definitions.hex_53.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanThetaAnFib
import Definitions.hex_c5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApplyPvNeZero
import Definitions.hex_50.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMapPhi
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnFibFrEqOfExLeftEq
import Definitions.hex_ca.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalMatrixIsRatOf
import Definitions.hex_eb.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvREqOfReadsSmul
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFormReindex
import Definitions.hex_6e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionary
import Definitions.hex_ef.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FramedPointGeneratorIsThetaLevelOne
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_35.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CastFrMemDom
import Definitions.hex_b0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelOneThetaEqSmulOfSelfDualLattice
import Definitions.hex_8d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkings
import Definitions.hex_0b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameEqOrthonormalMulTriangular
import Definitions.hex_5e.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaMultiplierUnitary
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NegBaseElementImNegBaseEmbedding
import Definitions.hex_95.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HostHalfRootAddConjEqOne
import Theorems.hex_bb.hex_55.Thm_GlobalTheory_FrameEquiv_GenMove_hostHalfRoot_add_conj_eq_one
import Theorems.hex_94.hex_27.Thm_GlobalTheory_FrameEquiv_GenMove_marked_congr
import Theorems.hex_a1.hex_37.Thm_GlobalTheory_FrameEquiv_GenMove_ne_zero_of_meanOne
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_c8.hex_1c.Thm_GlobalTheory_AnMove_anFib_move
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_8d.hex_e2.Thm_GlobalTheory_Dict_SameSp_EF_eq
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_Dict_SameSp_castFr_mem_dom
import Theorems.hex_f4.hex_46.Thm_GlobalTheory_Dict_ThetaOne_exists_eq_smul_of_isTheta1
import Theorems.hex_0d.hex_83.Thm_GlobalTheory_Dict_anFib_ex_eq
import Theorems.hex_e0.hex_f4.Thm_GlobalTheory_Dict_anFib_move
import Theorems.hex_b2.hex_0d.Thm_GlobalTheory_Dict_hx_eq_hermForm
import Theorems.hex_dc.hex_7e.Thm_GlobalTheory_Dict_hx_laws
import Theorems.hex_52.hex_17.Thm_GlobalTheory_Dict_isTheta1_of_reads_generator
import Theorems.hex_e1.hex_e9.Thm_GlobalTheory_FrameEquiv_anFib_fr_eq_of_ex_left_eq
import Theorems.hex_c8.hex_e4.Thm_GlobalTheory_FrameEquiv_evR_eq_of_reads_smul
import Theorems.hex_be.hex_15.Thm_GlobalTheory_FrameEquiv_exists_apply_pv_ne_zero
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_e6.Thm_GlobalTheory_ThFr_Hm_isHermitian
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_9d.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_EF_eq
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FrameEquiv GlobalTheory.FrameEquiv.GenMove
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Geo.Tor.Host E} {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} [Algebra c.F ℂ]
  {r g : ℕ}
namespace GlobalTheory.FrameEquiv.GenMove
theorem _root_.solution {X' X : Data E r} (h : SameSp X' X)
    {bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X'.Λ} {idx' : Fin g ≃ X'.Ψ × Fin r}
    {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {e : Fin g ≃ Lt1 Dw}
    {x' : Frame X'.Ψ r} {x : Frame X.Ψ r} {y y' y₂ : FrPt Xo c ℂ} (A : AnFib X' bas' idx' e x' X'.Λ y)
    (A₂ : AnFib X bas idx e x X.Λ y₂) (ga : GL (Fin r) E) (hs' : IsSympl X' bas') (hs : IsSympl X bas)
    (hx' : x' ∈ X'.dom) (hL' : SelfD X' X'.Λ) (hun : IsUn X ga)
    (hpv : ∀ v, pv X' idx' x' v = pv X idx (castFr h.psi x') v)
    (hty : ∀ j, rowType X' (idx' j) = rowType X (idx j)) (hA : l.A = 1)
    (e1 : mapL ga X'.Λ = X.Λ) (e2 : lact ga (castFr h.psi x') = x)
    {gM gA : Dw.La →ₗ[𝓞 E] Dw.La} (hlev : levR (gM, gA) y y')
    {mk' mk : Dw.La →ₗ[𝓞 E] (Fin r → E)} (hmk : IsMark l X.Λ mk) (hm' : A.Marked mk') (hm : A₂.Marked mk)
    (hc : ∀ a ∈ Mfr l • (⊤ : Submodule (𝓞 E) Dw.La), ∃ u ∈ X.Λ,
      (ga : Matrix (Fin r) (Fin r) E) *ᵥ mk' (gM a) = mk a + l.M • u)
    {θ θ₂ : (Fin g → ℂ) → ℂ} (hθ : A.Reads 1 y.s θ) (hθ₂ : A₂.Reads 1 y₂.s θ₂)
    (h1 : MeanOne X' bas' idx' x' X'.Λ θ) :
    ∃ t : ℂ, θ₂ = t • θ ∧ (∃ v, θ (pv X' idx' x' v) ≠ 0) ∧
      (∀ v, pv X idx x ((ga : Matrix (Fin r) (Fin r) E) *ᵥ v) = pv X' idx' x' v) ∧
      (∀ z w, hx X bas idx x z w = hx X' bas' idx' x' z w) ∧
      ∀ (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), ∀ f ∈ sec Xo c a n, evR Xo c f y₂ = t ^ n * evR Xo c f y' := by
  obtain ⟨A', hR', hM'⟩ := GlobalTheory.AnMove.anFib_move E H Dw l Xo c r g X' bas' idx' e x' _ y y' A hs' hx' hL' gM gA hlev
  obtain ⟨hd, -, hsd, A'', hR'', -, hM''⟩ := GlobalTheory.Dict.anFib_move E H Dw l Xo c r g X' X h bas' idx' bas idx e x' _ y' A' ga
    hs' hs hx' hL' hun hpv hty
  have hR := hR'' _ (hR' _ hθ)
  have hM := hM'' _ (hM' _ hm')
  have hx1 := h.castFr_mem_dom hx'
  obtain ⟨-, -, him', -⟩ := hx_laws E r X' g bas' idx' 0 hs' Even.zero x' hx'
  obtain ⟨-, -, -, -, -, -, huniq, hinv⟩ := hx_laws E r X g bas idx 0 hs Even.zero _ hx1
  obtain ⟨-, hpv2, -, hhx2⟩ := hinv ga hun
  have hhx (z w) : hx X bas idx (lact ga (castFr h.psi x')) z w = hx X' bas' idx' x' z w := by
    rw [hhx2, hx_eq_hermForm idx']
    refine ((huniq X.Λ X.Λ_span).2 _ (Hm_isHermitian idx' hs' hx') (fun u _ v _ => ?_) z w).symm
    rw [← hpv, ← hpv, ← hx_eq_hermForm, him', h.EF_eq]
  clear hR'' hM''
  revert A'' hd hsd
  rw [e1]
  subst e2
  intro hd hsd A'' hR hM
  have hM2 : A''.Marked mk := marked_congr A'' hM hc
  have hex := GlobalTheory.Dict.anFib_ex_eq E H Dw l Xo c r g X bas idx e _ _ y' y₂ A'' A₂ hs hd hsd hA mk hmk hM2 hm
  have hfr := GlobalTheory.FrameEquiv.anFib_fr_eq_of_ex_left_eq E H Dw l Xo c r g X bas idx e _ _ y' y₂ A'' A₂ hs hd hsd hex
  have t1 := isTheta1_of_reads_generator E H Dw l Xo c r g X bas idx e _ _ y' A'' hs hd hsd θ hR
  have t2 := isTheta1_of_reads_generator E H Dw l Xo c r g X bas idx e _ _ y₂ A₂ hs hd hsd θ₂ hθ₂
  have hne := ne_zero_of_meanOne h1
  obtain ⟨t, ht⟩ := ThetaOne.exists_eq_smul_of_isTheta1 E r X g bas idx 0 hs Even.zero (H.w0 : E) H.w0.2
    (hostHalfRoot_add_conj_eq_one H) _ hsd _ hd θ₂ θ t2 t1 hne
  refine ⟨t, ht, exists_apply_pv_ne_zero E r X' g bas' idx' hs' x' hx' θ t1.1.continuous hne,
    fun v => (hpv2 v).trans (hpv v).symm, hhx, ?_⟩
  exact GlobalTheory.FrameEquiv.evR_eq_of_reads_smul E H Dw l Xo c r g X bas idx e _ _ y' y₂ A'' A₂ hs hd hsd hex hfr θ t hR (ht ▸ hθ₂)
end GlobalTheory.FrameEquiv.GenMove
