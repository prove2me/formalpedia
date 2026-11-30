-- Prove2me | solution 1 for GlobalTheory.AbelianLetters.fderiv_ratio_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:58:27.215534+00:00
-- url     : https://prove2.me/submissions/f18766c3-9cd4-4cb3-8e6c-1a806ac6da89

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_02.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FderivTorusCoordinateRatioEqZeroOfTangent
import Theorems.hex_13.hex_ae.Thm_GlobalTheory_AbelianLetters_fderiv_eq_zero_of_smul
import Theorems.hex_b9.hex_65.Thm_GlobalTheory_AbelianLetters_top_le_wchart_nsmul
import Theorems.hex_25.hex_92.Thm_GlobalTheory_AbelianLetters_top_le_wchart_pull
import Theorems.hex_68.hex_c2.Thm_GlobalTheory_AbelianLetters_valR_of_isPull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_b2.hex_39.Thm_GlobalTheory_HolHom_holAt_of_isHolTo
import Theorems.hex_dc.hex_ae.Thm_GlobalTheory_HolHom_isDerivAt0_iff
import Theorems.hex_f0.hex_45.Thm_GlobalTheory_HolHom_le_preimage_dual_iff
import Theorems.hex_ea.hex_99.Thm_GlobalTheory_HolHom_le_preimage_iff
import Theorems.hex_40.hex_39.Thm_GlobalTheory_HolHom_valR_spMap
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries
open GlobalTheory GlobalTheory.AbelianLetters
namespace GlobalTheory.AbelianLetters
theorem _root_.solution : ∀ [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ] (D : Out.DegPre ℂ) (g n : ℕ) (ex : (Fin g → ℂ) → Out.GtPtF D ℂ) (sB : ∀ Tt : Over (Sp ℂ), (Tt ⟶ D.P.A) → Out.GtPt D Tt), (∀ Tt b, (sB Tt b).b = b ^ n) → (∀ Tt b b', Out.GtPt.IsAdd (sB Tt b) (sB Tt b') (sB Tt (b * b'))) → (∀ (Tt Tt' : Over (Sp ℂ)) (h : Tt' ⟶ Tt) b, Out.GtPt.IsPull h.left (sB Tt b) (sB Tt' (h ≫ b))) → (∀ z z', (ex z).IsAdd (ex z') (ex (z + z'))) → IsHolTo Set.univ (fun z => (show Sp ℂ ⟶ _ from (ex z).b.left)) → (∀ x j, DifferentiableOn ℂ (fun z => chiVal (ex z) x j) {z | ⊤ ≤ LB.wchart D.P.L (Out.DegPre.gtφ D ℂ (ex z).b x) j}) → 0 < n → ∀ u : D.X → (Fin g → ℂ) → ℂ, IsRatio ex n (sB D.P.A (𝟙 _)) u → (∀ x, DifferentiableAt ℂ (u x) 0) → (∀ x, u x 0 = 1) → ∀ (v : epsR ℂ ⟶ D.P.A) (ν : Out.GtPt D (epsR ℂ)) (z : Fin g → ℂ), Out.GtPt.IsPull (spMap (epsScaleR ((n : ℂ)⁻¹))) (sB (epsR ℂ) v) ν → IsDerivAt0 (fun z => (show Sp ℂ ⟶ _ from (ex z).b.left)) z v.left → (∀ x j, ⊤ ≤ LB.wchart D.P.L (Out.DegPre.gtφT D (epsR ℂ) ν.b x) j → valR (A := DualNumber ℂ) (𝟙 _) _ ((ν.s x).s j).val = TrivSqZeroExt.inl (chiVal (ex 0) x j) + TrivSqZeroExt.inr (fderiv ℂ (fun z => chiVal (ex z) x j) 0 z)) → ∀ x, fderiv ℂ (u x) 0 z = 0 := by
  intro _ _ D g n ex sB hb _ hpull hadd hol _ hn u hu hud hu0 v ν z hν hv hval x
  have hv' := (HolHom.isDerivAt0_iff _ _ _).1 hv
  have hH := HolHom.holAt_of_isHolTo hol (Set.mem_univ 0)
  have hp := hpull _ _ v (𝟙 _)
  rw [Category.comp_id] at hp
  obtain ⟨j, hj⟩ : ∃ j, ⊤ ≤ (show Sp ℂ ⟶ _ from (ex 0).b.left) ⁻¹ᵁ
      LB.wchart D.P.L (Out.DegPre.gtφT D D.P.A (sB D.P.A (𝟙 _)).b x) j := by
    choose j hj using fun k => exists_chart D.P.isLB (Out.DegPre.gtφT D D.P.A (sB D.P.A (𝟙 _)).b x k
      ((show Sp ℂ ⟶ _ from (ex 0).b.left) (default : PrimeSpectrum ℂ)))
    exact ⟨j, (HolHom.le_preimage_iff _ _).2 (Set.mem_iInter.2 hj)⟩
  have hvW := (HolHom.le_preimage_dual_iff hv'.1 _).2 hj
  have h1 := (top_le_wchart_pull hp.1 x j).2 hvW
  have h2 := (top_le_wchart_pull hν.1 x j).2 (fun p _ => h1 trivial)
  have e1 := valR_of_isPull hν x j
  have e2 := valR_of_isPull hp x j
  have e3 := HolHom.valR_spMap (epsScaleR ((n : ℂ)⁻¹)) (𝟙 (Sp (DualNumber ℂ)))
    (LB.wchart D.P.L (Out.DegPre.gtφT D (epsR ℂ) (sB (epsR ℂ) v).b x) j) h1 (((sB (epsR ℂ) v).s x).s j).val
  rw [Category.comp_id] at e3
  have e4 := congrArg TrivSqZeroExt.snd ((hval x j h2).symm.trans (e1.trans (e3.trans (congrArg _ e2))))
  have e5 : ∀ a : DualNumber ℂ, TrivSqZeroExt.snd (epsScaleR ((n : ℂ)⁻¹) a) = (n : ℂ)⁻¹ * TrivSqZeroExt.snd a := by
    intro a
    simp [epsScaleR]
  replace e4 := e4.trans ((e5 _).trans (congrArg (_ * ·) (hv'.2 _ hj _)))
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add] at e4
  obtain ⟨hev, hd⟩ := hH _ hj
  exact fderiv_eq_zero_of_smul (F := fun z' => chiVal (ex z') x j) (Nat.cast_ne_zero.2 hn.ne') (hud x) (hu0 x)
    (hd (((sB D.P.A (𝟙 _)).s x).s j).val)
    ((HolHom.valR_eq _ _ hj _).trans_ne ((((sB D.P.A (𝟙 _)).s x).s j).isUnit.map (HolHom.evalHom _ _ hj)).ne_zero)
    (hev.mono fun z' hz' => hu x z' j ((top_le_wchart_nsmul hadd (hb _ _) z' x j).2 hz')) e4
end GlobalTheory.AbelianLetters
