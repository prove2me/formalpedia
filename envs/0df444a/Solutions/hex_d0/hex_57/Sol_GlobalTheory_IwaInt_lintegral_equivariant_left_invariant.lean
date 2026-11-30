-- Prove2me | solution 1 for GlobalTheory.IwaInt.lintegral_equivariant_left_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:06:48.183993+00:00
-- url     : https://prove2.me/submissions/b3ebc2a3-ceb2-434a-a27f-da5c7ed337be

import Mathlib
import Definitions.hex_64.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InstSecondCountableSub
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralEquivariantLeftInvariant
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.Dec GlobalTheory.IwaInt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.IwaInt
open Formalism.REAL
namespace GlobalTheory.IwaInt
theorem _root_.solution : ∀ (G K B : Type) [Group G] [Group K] [Group B] [MeasurableSpace G] [MeasurableSpace K] [MeasurableSpace B]
    [MeasurableMul₂ G] [MeasurableInv G] [MeasurableMul₂ B] [MeasurableInv B] [MeasurableMul K]
    (i : K →* G) (j : B →* G) (β : G → B) (ν : Measure K) (lam : Measure G) (μ : Measure B) (D : B → ENNReal),
    Measurable i → Measurable j → Measurable β →
    (∀ x, ∃ k, x = i k * j (β x)) → (∀ x b, β (x * j b) = β x * b) → (∀ k x, β (i k * x) = β x) →
    IsProbabilityMeasure ν → ν.IsMulRightInvariant →
    SigmaFinite lam → lam ≠ 0 → lam.IsMulLeftInvariant → (∀ b, Measure.map (fun x => x * j b) lam = lam) →
    SigmaFinite μ → μ ≠ 0 → μ.IsMulLeftInvariant →
    Measurable D → (∀ b, D b ≠ 0 ∧ D b ≠ ⊤) → (∀ a b, D (a * b) = D a * D b) →
    (∀ b, μ = D b • Measure.map (fun x => x * b) μ) →
    ∀ H : G → ENNReal, Measurable H → (∀ x b, H (x * j b) = H x * D b) →
    ∀ y : G, ∫⁻ k, H (y * i k) ∂ν = ∫⁻ k, H (i k) ∂ν := by
  intro G K B _ _ _ _ _ _ _ _ _ _ _ i j β ν lam μ D hi hj hβ hdec hr hl hν1 hν2 hl1 hl2 hl3 hl4 hm1 hm2 hm3
    hD hD0 hDm hμ H hH hHe y
  obtain ⟨s, hs, -, hs0, hs1⟩ := Measure.exists_subset_measure_lt_top (μ := μ) (r := 0) MeasurableSet.univ
    (Measure.measure_univ_pos.2 hm2)
  set φ : B → ENNReal := s.indicator 1 with hφ
  have hφm : Measurable φ := measurable_one.indicator hs
  have hφi : ∫⁻ b, φ b ∂μ = μ s := by rw [hφ, lintegral_indicator_one hs]
  have hmr : ∀ (h : B → ENNReal) (b : B), Measurable h → ∫⁻ x, h x ∂μ = D b * ∫⁻ x, h (x * b) ∂μ := by
    intro h b hh
    conv_lhs => rw [hμ b]
    rw [lintegral_smul_measure, lintegral_map hh (measurable_mul_const b), smul_eq_mul]
  let Rf : (G → ENNReal) → G → ENNReal := fun f x => ∫⁻ b, f (x * (j b)⁻¹) ∂μ
  have hjm : Measurable fun q : G × B => q.1 * (j q.2)⁻¹ := measurable_fst.mul (hj.comp measurable_snd).inv
  have hRm : ∀ f, Measurable f → Measurable (Rf f) := fun f hf =>
    Measurable.lintegral_prod_right' (f := fun q : G × B => f (q.1 * (j q.2)⁻¹)) (hf.comp hjm)
  have hRe : ∀ f, Measurable f → ∀ x b, Rf f (x * j b) = Rf f x * D b := fun f hf x b => by
    simp only [Rf]
    rw [hmr (fun z => f (x * j b * (j z)⁻¹)) b (hf.comp (hj.inv.const_mul _)), mul_comm]
    congr 1
    refine lintegral_congr fun z => ?_
    congr 1
    rw [map_mul]; group
  set C : ENNReal := ∫⁻ x, φ (β x) * D (β x) ∂lam with hC
  have hA : ∀ F : G → ENNReal, Measurable F → (∀ x b, F (x * j b) = F x * D b) →
      ∫⁻ x, F x * φ (β x) ∂lam = C * ∫⁻ k, F (i k) ∂ν := by
    intro F hF hFe
    calc ∫⁻ x, F x * φ (β x) ∂lam = ∫⁻ k, ∫⁻ x, F (i k * x) * φ (β x) ∂lam ∂ν := by
          have : ∀ k, ∫⁻ x, F (i k * x) * φ (β x) ∂lam = ∫⁻ x, F x * φ (β x) ∂lam := fun k => by
            rw [← lintegral_mul_left_eq_self (fun x => F x * φ (β x)) (i k)]
            simp only [hl]
          simp [this]
      _ = ∫⁻ x, ∫⁻ k, F (i k * x) * φ (β x) ∂ν ∂lam :=
          lintegral_lintegral_swap
            (((hF.comp ((hi.comp measurable_fst).mul measurable_snd)).mul
              ((hφm.comp hβ).comp measurable_snd)).aemeasurable)
      _ = ∫⁻ x, (φ (β x) * D (β x)) * ∫⁻ k, F (i k) ∂ν ∂lam := by
          refine lintegral_congr fun x => ?_
          obtain ⟨k₀, hk₀⟩ := hdec x
          rw [← lintegral_mul_right_eq_self (fun k => F (i k)) k₀,
            ← lintegral_const_mul _ (f := fun k => F (i (k * k₀))) (hF.comp (hi.comp (measurable_mul_const k₀)))]
          refine lintegral_congr fun k => ?_
          have : i k * x = i (k * k₀) * j (β x) := by rw [map_mul, mul_assoc, ← hk₀]
          rw [this, hFe]; ring
      _ = _ := by
          exact lintegral_mul_const _ ((hφm.comp hβ).mul (hD.comp hβ))
  have hB : ∀ f : G → ENNReal, Measurable f → μ s * ∫⁻ x, f x ∂lam = C * ∫⁻ k, Rf f (i k) ∂ν := by
    intro f hf
    rw [← hA _ (hRm f hf) (hRe f hf)]
    calc μ s * ∫⁻ x, f x ∂lam = ∫⁻ x, ∫⁻ b, f x * φ (β (x * j b)) ∂μ ∂lam := by
          rw [← lintegral_const_mul _ hf]
          refine lintegral_congr fun x => ?_
          simp only [hr]
          rw [lintegral_const_mul _ (f := fun b => φ (β x * b)) (hφm.comp (measurable_const_mul _)),
            lintegral_mul_left_eq_self φ, hφi, mul_comm]
      _ = ∫⁻ b, ∫⁻ x, f x * φ (β (x * j b)) ∂lam ∂μ :=
          lintegral_lintegral_swap
            (((hf.comp measurable_fst).mul
              ((hφm.comp hβ).comp (measurable_fst.mul (hj.comp measurable_snd)))).aemeasurable)
      _ = ∫⁻ b, ∫⁻ x, f (x * (j b)⁻¹) * φ (β x) ∂lam ∂μ := by
          refine lintegral_congr fun b => ?_
          conv_rhs => rw [← hl4 b]
          rw [lintegral_map (f := fun x => f (x * (j b)⁻¹) * φ (β x))
            ((hf.comp (measurable_mul_const _)).mul (hφm.comp hβ)) (measurable_mul_const _)]
          simp
      _ = ∫⁻ x, ∫⁻ b, f (x * (j b)⁻¹) * φ (β x) ∂μ ∂lam :=
          (lintegral_lintegral_swap
            (((hf.comp hjm).mul ((hφm.comp hβ).comp measurable_fst)).aemeasurable)).symm
      _ = _ := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_mul_const _ (f := fun b => f (x * (j b)⁻¹)) (hf.comp (hj.inv.const_mul _))]
  obtain ⟨g, hg0, hgm, hg1⟩ := exists_pos_lintegral_lt_of_sigmaFinite lam (ε := 1) one_ne_zero
  have hgm' : Measurable fun x => (g x : ENNReal) := hgm.coe_nnreal_ennreal
  have hposI : ∀ {X : Type} [MeasurableSpace X] (m : Measure X) (u : X → ENNReal), m ≠ 0 → Measurable u →
      (∀ x, u x ≠ 0) → ∫⁻ x, u x ∂m ≠ 0 := by
    intro X _ m u hm hu h0 h
    rw [lintegral_eq_zero_iff hu] at h
    have : ∀ᵐ x ∂m, False := h.mono fun x hx => h0 x hx
    rw [ae_iff] at this
    exact hm (by simpa using this)
  have hg := hB _ hgm'
  have hC0 : C ≠ 0 := by
    intro h
    rw [h, zero_mul] at hg
    exact mul_ne_zero hs0.ne' (hposI lam _ hl2 hgm' fun x => by simpa using (hg0 x).ne') hg
  have hC1 : C ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_mul (hposI ν (fun k => Rf (fun x => (g x : ENNReal)) (i k)) (IsProbabilityMeasure.ne_zero ν) ((hRm _ hgm').comp hi) fun k =>
      hposI μ _ hm2 (hgm'.comp (hj.inv.const_mul _)) fun x => by simpa using (hg0 _).ne')] at hg
    exact ENNReal.mul_ne_top hs1.ne (hg1.trans ENNReal.one_lt_top).ne hg
  let f : G → ENNReal := fun x => H x * (D (β x))⁻¹ * φ (β x)⁻¹
  have hfm : Measurable f := (hH.mul (hD.comp hβ).inv).mul (hφm.comp hβ.inv)
  have hRf : ∀ x, Rf f x = μ s * H x := fun x => by
    have e1 : ∀ b, f (x * (j b)⁻¹) = H x * (D (β x))⁻¹ * φ (b * (β x)⁻¹) := fun b => by
      simp only [f]
      rw [← map_inv, hHe, hr, hDm, ENNReal.mul_inv (Or.inl (hD0 _).1) (Or.inl (hD0 _).2), _root_.mul_inv_rev,
        inv_inv]
      have := ENNReal.mul_inv_cancel (hD0 b⁻¹).1 (hD0 b⁻¹).2
      calc _ = H x * (D (β x))⁻¹ * φ (b * (β x)⁻¹) * (D b⁻¹ * (D b⁻¹)⁻¹) := by ring
        _ = _ := by rw [this, mul_one]
    simp only [Rf, e1]
    rw [lintegral_const_mul _ (f := fun b => φ (b * (β x)⁻¹)) (hφm.comp (measurable_mul_const _)),
      hmr (fun b => φ (b * (β x)⁻¹)) (β x) (hφm.comp (measurable_mul_const _))]
    simp only [mul_inv_cancel_right, hφi]
    have := ENNReal.inv_mul_cancel (hD0 (β x)).1 (hD0 (β x)).2
    calc _ = μ s * H x * ((D (β x))⁻¹ * D (β x)) := by ring
      _ = _ := by rw [this, mul_one]
  have h1 := hB f hfm
  have h2 := hB (fun x => f (y * x)) (hfm.comp (measurable_const_mul y))
  have h3 : ∀ x, Rf (fun x => f (y * x)) x = Rf f (y * x) := fun x => by simp only [Rf, mul_assoc]
  rw [lintegral_mul_left_eq_self f y, h1, ENNReal.mul_right_inj hC0 hC1] at h2
  simp only [h3, hRf] at h2
  rw [lintegral_const_mul' _ _ hs1.ne, lintegral_const_mul' _ _ hs1.ne, ENNReal.mul_right_inj hs0.ne' hs1.ne] at h2
  exact h2.symm
end GlobalTheory.IwaInt
