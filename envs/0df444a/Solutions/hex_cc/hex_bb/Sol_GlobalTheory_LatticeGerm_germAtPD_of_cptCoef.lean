-- Prove2me | solution 1 for GlobalTheory.LatticeGerm.germAtPD_of_cptCoef
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:45:24.81546+00:00
-- url     : https://prove2.me/submissions/7c9c5508-d2a1-4553-9460-f7e5be476e0d

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_6d.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateBound
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Definitions.hex_dc.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX_UwTop
import Definitions.hex_2c.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStep
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_d0.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralBoundOfParts
import Definitions.hex_08.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeSumOfCompactCoefficientPositivity
import Definitions.hex_37.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocalOfFibres
import Theorems.hex_e5.hex_64.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_bz_btOf
import Theorems.hex_5f.hex_3c.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_inner_real_smul_smul
import Theorems.hex_f8.hex_79.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_kolmogorov
import Theorems.hex_b4.hex_e4.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_measurableSet_ne_zero
import Theorems.hex_27.hex_a4.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_vec_continuousOn
import Theorems.hex_39.hex_34.Thm_Formalism_FourierDecayAlt_P_GermRealisation_ae_ne_zero
import Theorems.hex_b2.hex_6c.Thm_Formalism_FourierDecayAlt_P_GermRealisation_integral_inner_self_eq
import Theorems.hex_55.hex_c6.Thm_Formalism_FourierDecayAlt_P_LastBlockContinuity_isLocPt_app
import Theorems.hex_c4.hex_59.Thm_Formalism_FourierDecayAlt_P_PBK_GermD_germLoc_tail
import Theorems.hex_a1.hex_67.Thm_Formalism_FourierDecayAlt_P_PBK_integral_norm_cvec_sq
import Theorems.hex_9d.hex_08.Thm_Formalism_FourierDecayAlt_P_PBK_memLp_cvec
import Theorems.hex_7f.hex_46.Thm_GlobalTheory_LatticeGerm_btOf_stronglyMeasurable
import Theorems.hex_ff.hex_01.Thm_GlobalTheory_LatticeGerm_exists_pd_of_germData
import Theorems.hex_01.hex_e1.Thm_GlobalTheory_LatticeGerm_inv_sqrt_pi_pow
import Theorems.hex_d3.hex_0e.Thm_GlobalTheory_LatticeGerm_np_cont
import Theorems.hex_36.hex_5c.Thm_GlobalTheory_LatticeGerm_np_integral
import Theorems.hex_f3.hex_4f.Thm_GlobalTheory_LatticeGerm_np_psd
import Theorems.hex_da.hex_9c.Thm_GlobalTheory_LatticeGerm_pdDual_smul
import Theorems.hex_ad.hex_8d.Thm_GlobalTheory_LatticeGerm_psi_cStd
import Theorems.hex_d6.hex_b0.Thm_GlobalTheory_LatticeGerm_rate_low
import Theorems.hex_c2.hex_31.Thm_GlobalTheory_LatticeGerm_rate_top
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.LatticeGerm
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem solution (hA : P5.ThmPActualCpt) (p : KB.Pl P Wp Wq) {nn : ℝ → ℝ} (hnn : ∀ y, 0 < nn y)
    {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hF : KB.CptCoef p.T.base F) {Cb : ℝ}
    (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (Y : Finset ℝ) (K N : ℕ) : CutBP.GermAtPD p nn F Y K N := by
  intro b s hb hs hbs h hh w hw hN hBdd
  have hs0 : s ≠ 0 := by omega
  obtain ⟨SS, hSS⟩ := hBdd w ⟨hw.1, by omega, [], rfl, Nat.zero_le _, by simp⟩
  have hSS' : ∀ t : ℂ, t ≠ 0 → TBB.Ew p nn F (b + s - 2) w (h ++ [(s - 1, t)]) ≤ SS :=
    fun t ht => hSS ⟨⟨t, ht⟩, rfl⟩
  obtain ⟨H, i1, i2, i3, Vec, hVec⟩ := GermFibreKernels.kolmogorov (TBB.NP p nn F (b + s - 1) w)
    (np_psd hA p hnn hF _ hbs w hw.1)
  have hrate : RateAt p nn F b s w h := by
    rcases Nat.lt_or_ge (b + s - 1) (P.r + 1) with hlt | hge
    · exact rate_low p hnn hF b s hb hs (by omega) w h hh
    · exact rate_top p hnn hF hCb b s hb hs (by omega) w hw.1 h hh
  have hcont : ∀ m, 1 ≤ m → ∀ a : C.LPt, D.ptSize a + m = b + s - 1 →
      ContinuousOn (fun c : ℂ => Vec (a ++ [(m, c)])) {0}ᶜ := fun m hm a ha =>
    GermFibreKernels.vec_continuousOn _ Vec hVec (fun c => a ++ [(m, c)]) {0}ᶜ
      (np_cont p hnn hF hCb _ hbs w hw.1 a a m hm ha ha)
  have hlocX : ∀ x : ℂ, x ≠ 0 → D.IsLocPt (GermRealisation.ptX s h x) (b + s - 2) := fun x hx =>
    LastBlockContinuity.isLocPt_app hh.1 (by omega) (inv_ne_zero hx) (by rw [hh.2]; omega)
  have hV : ∀ a c, GermFibreKernels.vOf 1 Vec a c = Vec (a ++ [(1, c)]) := by
    intro a c; simp [GermFibreKernels.vOf]
  have key : ∀ x x' : ℂ, x ≠ 0 → x' ≠ 0 →
      Integrable (fun c => ⟪GermFibreKernels.vOf 1 Vec (GermRealisation.ptX s h x) c, GermFibreKernels.vOf 1 Vec (GermRealisation.ptX s h x') c⟫_ℂ) ∧
      ∫ c, ⟪GermFibreKernels.vOf 1 Vec (GermRealisation.ptX s h x) c, GermFibreKernels.vOf 1 Vec (GermRealisation.ptX s h x') c⟫_ℂ =
        TBB.NP p nn F (b + s - 2) w (GermRealisation.ptX s h x) (GermRealisation.ptX s h x') := by
    intro x x' hx hx'
    have := np_integral hA p nn hF hCb (b + s - 2) (by omega) w hw.1 _ _ (hlocX x hx) (hlocX x' hx')
    rw [show b + s - 2 + 1 = b + s - 1 by omega] at this
    simpa only [hV, hVec] using this
  have memV : ∀ x : ℂ, x ≠ 0 → MemLp (GermFibreKernels.vOf 1 Vec (GermRealisation.ptX s h x)) 2 volume := by
    intro x hx
    have h1 : ContinuousOn (GermFibreKernels.vOf 1 Vec (GermRealisation.ptX s h x)) {0}ᶜ :=
      continuousOn_const.smul (hcont 1 le_rfl (GermRealisation.ptX s h x) (by rw [(hlocX x hx).2]; omega))
    have h2 := h1.aestronglyMeasurable (μ := volume) GermFibreKernels.measurableSet_ne_zero
    rw [Measure.restrict_eq_self_of_ae_mem (by filter_upwards [GermRealisation.ae_ne_zero] with z hz using hz)] at h2
    refine (memLp_two_iff_integrable_sq_norm h2).2 ?_
    refine (key x x hx hx).1.re.congr (Eventually.of_forall fun c => ?_)
    simp only
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hdiag : ∀ x : ℂ, x ≠ 0 → TBB.NP p nn F (b + s - 2) w (GermRealisation.ptX s h x) (GermRealisation.ptX s h x) =
      ((∫ D, ‖GermRealisation.utOf s (GermFibreKernels.vOf 1 Vec) h x D‖ ^ 2 : ℝ) : ℂ) := by
    intro x hx
    rw [← (key x x hx hx).2, GermRealisation.integral_inner_self_eq, ← PBK.integral_norm_cvec_sq s _ x hx,
      GermRealisation.cvec_utOf s _ h x hx]
  have hsup : ∀ x : ℂ, x ≠ 0 → ∫ D, ‖GermRealisation.utOf s (GermFibreKernels.vOf 1 Vec) h x D‖ ^ 2 ≤ SS := by
    intro x hx
    have h1 := hSS' x⁻¹ (inv_ne_zero hx)
    unfold TBB.Ew at h1
    have h2 := hdiag x hx
    unfold GermRealisation.ptX at h2
    rwa [h2, Complex.ofReal_re] at h1
  set d : ℝ := (Real.pi ^ (2 * (s - 1)))⁻¹ with hd
  have hszs : D.ptSize h + s = b + s - 1 := by rw [hh.2]; omega
  have hGD : PBK.GermD s cStd ((-1) ^ (s + 1)) ({h} : Finset C.LPt) (GermRealisation.utOf s (GermFibreKernels.vOf 1 Vec))
      (GermFibreKernels.btOf s d Vec) SS := by
    refine ⟨hs0, by simp [cStd], by simp, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h' hh' <;>
      rw [Finset.mem_singleton] at hh' <;> subst hh'
    · intro x hx
      exact (PBK.memLp_cvec s _ x hx).2 (by rw [GermRealisation.cvec_utOf s _ h' x hx]; exact memV x hx)
    · exact hsup
    · exact btOf_stronglyMeasurable s hs0 d Vec h' (hcont s (by omega) h' hszs)
    · intro K' hKc hK0
      have hsub : K' ⊆ {0}ᶜ := fun z hz hz0 => hK0 (by rw [Set.mem_singleton_iff.1 hz0] at hz; exact hz)
      have hc : ContinuousOn (fun z => ‖(((√d)⁻¹ : ℝ) : ℂ) • Vec (h' ++ [(s, z)])‖ ^ 2) K' :=
        ((continuousOn_const.smul (hcont s (by omega) h' hszs)).norm.pow 2).mono hsub
      refine (hc.congr fun z hz => ?_).integrableOn_compact hKc
      rw [GermFibreKernels.bz_btOf s hs0 d Vec h' z (fun h0 => hK0 (h0 ▸ hz))]
    · intro K' hKc hK0
      obtain ⟨Cst, hC⟩ := hrate H Vec hVec K' hKc hK0
      exact ⟨Cst, fun x hx => Eventually.of_forall fun D hD => hC x hx D hD⟩
  set Gk : C.LPt × ℂ → C.LPt × ℂ → ℂ := fun q q' =>
    TBB.NP p nn F (b + s - 2) w (GermRealisation.ptX s q.1 q.2) (GermRealisation.ptX s q'.1 q'.2) with hGk
  obtain ⟨hint, Pua, Paa, hblk, ⟨B', hB'⟩, hlim⟩ := hGD.germLoc_tail Gk (by
      intro h1 hh1 h2 hh2 x x' hx hx'
      rw [Finset.mem_singleton] at hh1 hh2
      rw [hh1, hh2]
      simp only [hGk, PBK.gramL, PBK.Uc]
      rw [GermRealisation.cvec_utOf s _ h x hx, GermRealisation.cvec_utOf s _ h x' hx', (key x x' hx hx').2])
    (PBK.Nhat s cStd (GermFibreKernels.btOf s d Vec)) (fun _ _ _ _ _ => rfl)
  have hdata : PBC.GermData (f := 1) {h} (fun _ => Gk) (fun _ => Pua) (fun _ => Paa)
      (fun _ => PBK.Nhat s cStd (GermFibreKernels.btOf s d Vec)) := by
    refine ⟨fun _ Xs hXs => hblk Xs hXs, ⟨max SS B' ⊔ 0, le_max_right _ _, fun _ q hq x hx => ?_⟩,
      fun _ q hq q' hq' σ => (hlim q hq q' hq' σ).1, fun _ q hq q' hq' σ => (hlim q hq q' hq' σ).2.1,
      fun _ q hq q' hq' σ => (hlim q hq q' hq' σ).2.2⟩
    refine ⟨?_, (hB' q hq x hx).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    rw [Finset.mem_singleton] at hq
    rw [hq]
    simp only [hGk]
    rw [hdiag x hx, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun _ => by positivity)]
    exact (hsup x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hE : ∀ z : ℂ, ((TBB.Ew p nn F (b + s - 1) w (h ++ [(s, z)]) : ℝ) : ℂ) =
      ⟪Vec (h ++ [(s, z)]), Vec (h ++ [(s, z)])⟫_ℂ := by
    intro z
    unfold TBB.Ew
    rw [hVec, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdens : ∀ z : ℂ, z ≠ 0 → ⟪PBK.bz s (GermFibreKernels.btOf s d Vec h) z, PBK.bz s (GermFibreKernels.btOf s d Vec h) z⟫_ℂ =
      ((Real.pi ^ (2 * (s - 1)) : ℝ) : ℂ) * (TBB.Ew p nn F (b + s - 1) w (h ++ [(s, z)]) : ℂ) := by
    intro z hz
    rw [GermFibreKernels.bz_btOf s hs0 d Vec h z hz, GermFibreKernels.inner_real_smul_smul, hE, hd, inv_sqrt_pi_pow, ← pow_add, two_mul]
  have hp0 : ((Real.pi ^ (2 * (s - 1)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  refine ⟨?_, ?_, fun ω₁ ω₂ hω => ?_⟩
  · have h1 := np_cont p hnn hF hCb _ hbs w hw.1 h h s (by omega) hszs hszs
    exact Complex.continuous_re.comp_continuousOn (ContinuousOn.comp
      (g := fun cc : ℂ × ℂ => TBB.NP p nn F (b + s - 1) w (h ++ [(s, cc.1)]) (h ++ [(s, cc.2)]))
      (f := fun z : ℂ => (z, z)) h1 (continuousOn_id.prodMk continuousOn_id) (fun z hz => ⟨hz, hz⟩))
  · have h1 := ((hint h (Finset.mem_singleton_self h) h (Finset.mem_singleton_self h)).const_mul
      ((Real.pi ^ (2 * (s - 1)) : ℝ) : ℂ)⁻¹).re
    refine h1.congr ?_
    filter_upwards [GermRealisation.ae_ne_zero] with z hz
    rw [hdens z hz, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
    simp
  · obtain ⟨A, hApd, hAb⟩ := exists_pd_of_germData h Gk Pua Paa _ hdata ω₁ ω₂ hω
    set l : ℝ := Real.pi⁻¹ * (Real.pi ^ (2 * (s - 1)))⁻¹ with hl
    have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := mul_le_one₀ (inv_le_one_of_one_le₀ hpi1) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ hpi1))
    refine ⟨fun σ => (l : ℂ) * A σ, pdDual_smul hApd l hl0, fun σ _ => ?_⟩
    have hNh : PBK.Nhat s cStd (GermFibreKernels.btOf s d Vec) σ h h = ((Real.pi ^ (2 * (s - 1)) : ℝ) : ℂ) *
        ∫ z : ℂ, P5.fsv σ z * (TBB.Ew p nn F (b + s - 1) w (h ++ [(s, z)]) : ℂ) := by
      unfold PBK.Nhat
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [GermRealisation.ae_ne_zero] with z hz
      rw [hdens z hz, psi_cStd, smul_eq_mul]
      ring
    have h1 := hAb σ
    simp only [hGk, GermRealisation.ptX, inv_inv] at h1
    refine le_trans ?_ h1
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
    have e : (Real.pi⁻¹ : ℂ) * (∫ z : ℂ, P5.fsv σ z * (TBB.Ew p nn F (b + s - 1) w (h ++ [(s, z)]) : ℂ)) +
        (l : ℂ) * A σ = (l : ℂ) * (PBK.Nhat s cStd (GermFibreKernels.btOf s d Vec) σ h h + A σ) := by
      have e1 : (l : ℂ) * ((Real.pi ^ (2 * (s - 1)) : ℝ) : ℂ) = (Real.pi⁻¹ : ℂ) := by
        rw [← Complex.ofReal_mul, hl, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, Complex.ofReal_inv]
      rw [hNh, mul_add, ← mul_assoc, e1]
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0]
    exact mul_le_of_le_one_left (norm_nonneg _) hl1
