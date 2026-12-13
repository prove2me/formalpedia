-- Prove2me | solution 1 for RoughSurfaceScattering.dirichlet_unique_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T13:15:28.666704+00:00
-- url     : https://prove2.me/submissions/e47800a3-c266-42b7-b41a-743ae7af47e8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_02.hex_c1.Thm_RoughSurfaceScattering_divergence_halfdisc
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_26.hex_06.Thm_RoughSurfaceScattering_besselJ0_asymptotics
import Theorems.hex_b5.hex_5c.Thm_RoughSurfaceScattering_besselY0_asymptotics
import Theorems.hex_1f.hex_da.Thm_RoughSurfaceScattering_hankel01_outgoing
import Theorems.hex_d2.hex_d7.Thm_RoughSurfaceScattering_phi_sommerfeld
import Theorems.hex_db.hex_e4.Thm_RoughSurfaceScattering_Gimp_kernel_decay_c2
import Theorems.hex_f5.hex_d5.Thm_RoughSurfaceScattering_Gimp_helmholtz_x
import Theorems.hex_5b.hex_8d.Thm_RoughSurfaceScattering_helmholtz_descent_harmonic
import Theorems.hex_a1.hex_11.Thm_RoughSurfaceScattering_harmonic_gradient_estimate_C_R3
import Theorems.hex_98.hex_93.Thm_RoughSurfaceScattering_halfplane_dprc_of_sommerfeld
import Theorems.hex_69.hex_fc.Thm_RoughSurfaceScattering_phi_helmholtz
import Theorems.hex_31.hex_cf.Thm_RoughSurfaceScattering_uprc_rep_every_height
import Theorems.hex_7e.hex_07.Thm_RoughSurfaceScattering_Phi_vertical_difference_decay
import Theorems.hex_50.hex_c4.Thm_RoughSurfaceScattering_helmholtz_unique_continuation
import Theorems.hex_53.hex_e2.Thm_RoughSurfaceScattering_helmholtz_gradient_estimate
import Theorems.hex_ed.hex_14.Thm_RoughSurfaceScattering_dirichlet_slab_bound
import Definitions.hex_6d.hex_71.Def_RSSD_core
import Theorems.hex_30.hex_34.Thm_RSSD_RLM_w_bdry_rep
import Theorems.hex_1f.hex_ac.Thm_RSSD_RLN_dir_main_ineq
import Theorems.hex_0b.hex_19.Thm_RSSD_RLN_V_cd2
import Theorems.hex_de.hex_f0.Thm_RSSD_RLN_V_helm2
import Theorems.hex_de.hex_c4.Thm_RSSD_RLN_V_ptb2

namespace RSSD

section

open ComplexConjugate

namespace RLM





open MeasureTheory Filter Topology
open RoughSurfaceScattering










lemma fderiv_conj {v : R2 → ℂ} {y : R2} (hd : DifferentiableAt ℝ v y) (u : R2) :
    fderiv ℝ (fun y => conj (v y)) y u = conj (fderiv ℝ v y u) := by
  have := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  have e : (fun y => conj (v y)) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) ∘ v := rfl
  rw [e, this]; rfl



variable {k : ℝ} {H : ℝ} {U : Set R2} {v : R2 → ℂ} {C : ℝ}





end RLM

end







section

open MeasureTheory Filter Topology
open RoughSurfaceScattering ComplexConjugate

attribute [local instance] instNACG_CLM2R5

namespace RLM






lemma norm_pt_le (a b : ℝ) : ‖(pt a b : R2)‖ ≤ |a| + |b| := by
  have : (pt a b : R2) = a • pt 1 0 + b • pt 0 1 := by ext i; fin_cases i <;> simp [pt]
  rw [this]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 : ‖(pt 1 0 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
  have h2 : ‖(pt 0 1 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt, Fin.sum_univ_two]
  rw [h1, h2]; simp












lemma w_le (t : ℝ) : (1 + |t|) ^ (-(3/2:ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)

lemma unit_e (a b : ℝ) (ha : |a| + |b| ≤ 1) : ‖(pt a b : R2)‖ ≤ 1 := (norm_pt_le a b).trans ha


end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM


lemma pt_dec (x y : ℝ) : (pt x y : R2) = x • pt 1 0 + y • pt 0 1 := by
  ext i; fin_cases i <;> simp [pt]








end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma f_le_fsup (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (s : ℝ) : f s ≤ fsup f := by
  obtain ⟨C, hC⟩ := hf.2.2.1
  exact le_ciSup ⟨C, by rintro _ ⟨t, rfl⟩; exact (le_abs_self _).trans (hC t)⟩ s


lemma pt0 (s y : ℝ) : (pt s y : R2) 0 = s := by simp [pt]
lemma pt1 (s y : ℝ) : (pt s y : R2) 1 = y := by simp [pt]




lemma path_tendsto (f : ℝ → ℝ) (s : ℝ) :
    Tendsto (fun ε : ℝ => (pt s (f s + ε) : R2)) (𝓝[>] 0) (𝓝 (gpt f s)) := by
  have c : Continuous fun ε : ℝ => (pt s (f s + ε) : R2) := by
    have e : (fun ε : ℝ => (pt s (f s + ε) : R2)) = fun ε => s • (pt 1 0 : R2) + (f s + ε) • (pt 0 1 : R2) :=
      funext fun ε => pt_dec _ _
    rw [e]; fun_prop
  have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [gpt] using this

lemma ev_band (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h) (s : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), f s < f s + ε ∧ f s + ε < h := by
  have hs := f_le_fsup f hf s
  have : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < h - f s :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))
  filter_upwards [this, self_mem_nhdsWithin] with ε h1 h2
  exact ⟨by linarith [show (0:ℝ) < ε from h2], by linarith⟩

lemma gpt_strip (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (h : ℝ) (hh : fsup f < h) (s : ℝ) :
    gpt f s ∈ stripPlus f h := by
  refine ⟨mem_closure_of_tendsto (path_tendsto f s) ?_, fun hu => ?_⟩
  · filter_upwards [ev_band f hf h hh s] with ε hε
    show f ((pt s (f s + ε) : R2) 0) < (pt s (f s + ε) : R2) 1
    rw [pt0, pt1]; exact hε.1
  · simp only [Uplus, mem_setOf_eq, gpt, pt1] at hu; linarith [f_le_fsup f hf s]



















end RLM

end







section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

lemma phi_shift (k : ℝ) (y x : R2) : Phi k y x = Phi k (y - x) 0 := by unfold Phi; simp







end RLM

end



section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG


lemma kp_nonneg (u : ℝ) : 0 ≤ kp u := by unfold kp; positivity
lemma rh_nonneg (u : ℝ) : 0 ≤ rh u := by unfold rh; positivity
lemma kp_neg (u : ℝ) : kp (-u) = kp u := by simp [kp]
lemma rh_neg (u : ℝ) : rh (-u) = rh u := by simp [rh]
lemma Ke_neg (u : ℝ) : Ke (-u) = Ke u := by simp [Ke, kp_neg]

lemma kp_cont : Continuous kp :=
  (continuous_const.add continuous_abs).rpow_const fun x =>
    Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)))
lemma rh_cont : Continuous rh :=
  (continuous_const.add continuous_abs).rpow_const fun x =>
    Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg one_pos (abs_nonneg x)))
lemma Ke_meas : Measurable Ke := ENNReal.measurable_ofReal.comp kp_cont.measurable

lemma rh_le_one (u : ℝ) : rh u ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg u]) (by norm_num)

lemma rh_anti {u v : ℝ} (h : |u| ≤ |v|) : rh v ≤ rh u :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)

lemma rh_half (u : ℝ) : rh (|u| / 2) ≤ 2 * rh u := by
  unfold rh
  have h0 : 0 < 1 + |u| := by positivity
  have e : |(|u| / 2)| = |u| / 2 := abs_of_nonneg (by positivity)
  rw [e]
  have h1 : (1 + |u|) / 2 ≤ 1 + |u| / 2 := by linarith [abs_nonneg u]
  calc (1 + |u| / 2) ^ (-(1/2:ℝ)) ≤ ((1 + |u|) / 2) ^ (-(1/2:ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num)
    _ = 2 ^ (1/2:ℝ) * (1 + |u|) ^ (-(1/2:ℝ)) := by
        rw [Real.div_rpow h0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_eq_mul_inv,
          inv_inv, mul_comm]
    _ ≤ 2 * (1 + |u|) ^ (-(1/2:ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        calc (2:ℝ) ^ (1/2:ℝ) ≤ 2 ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2

/-- `∫_d^∞ (1+u)^{-3/2} du = 2 (1+d)^{-1/2}` -/
lemma tail_real (d : ℝ) (hd : 0 ≤ d) :
    IntegrableOn kp (Ioi d) ∧ ∫ u in Ioi d, kp u = 2 * rh d := by
  set g : ℝ → ℝ := fun u => -2 * (1 + u) ^ (-(1/2:ℝ))
  have hder : ∀ x ∈ Ici d, HasDerivAt g (kp x) x := fun x hx => by
    have hx0 : 0 ≤ x := le_trans hd hx
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_id x).const_add 1
    have h2 := (h1.rpow_const (p := -(1/2:ℝ)) (Or.inl (by linarith))).const_mul (-2)
    have e : kp x = -2 * (1 * -(1/2:ℝ) * (1 + x) ^ (-(1/2:ℝ) - 1)) := by
      simp only [kp, abs_of_nonneg hx0]
      rw [show -(1/2:ℝ) - 1 = -(3/2) by norm_num]; ring
    rw [e]; exact h2
  have hpos : ∀ x ∈ Ioi d, 0 ≤ kp x := fun x _ => kp_nonneg x
  have hlim : Tendsto g atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa [g] using this.const_mul (-2)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hder hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hder hpos hlim]
  simp only [g, rh, abs_of_nonneg hd]; ring

lemma tail_l (d : ℝ) (hd : 0 ≤ d) : ∫⁻ u in Ici d, Ke u = ENNReal.ofReal (2 * rh d) := by
  obtain ⟨hi, he⟩ := tail_real d hd
  rw [← setLIntegral_congr Ioi_ae_eq_Ici, ← he]
  exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u => kp_nonneg u)).symm

/-- two-sided tail -/
lemma tail2 (d : ℝ) (hd : 0 ≤ d) :
    ∫⁻ u, {u : ℝ | d ≤ |u|}.indicator Ke u ≤ ENNReal.ofReal (4 * rh d) := by
  have hpt : ∀ u, {u : ℝ | d ≤ |u|}.indicator Ke u ≤
      (Ici d).indicator Ke u + (Ici d).indicator Ke (-u) := fun u => by
    by_cases hu : d ≤ |u|
    · rw [indicator_of_mem (show u ∈ {u : ℝ | d ≤ |u|} from hu)]
      rcases le_total 0 u with h | h
      · rw [abs_of_nonneg h] at hu
        rw [indicator_of_mem (show u ∈ Ici d from hu)]; exact le_self_add
      · rw [abs_of_nonpos h] at hu
        rw [indicator_of_mem (show -u ∈ Ici d from hu), Ke_neg]; exact le_add_self
    · rw [indicator_of_notMem (show u ∉ {u : ℝ | d ≤ |u|} from hu)]; exact bot_le
  have mi : Measurable ((Ici d).indicator Ke) := Ke_meas.indicator measurableSet_Ici
  calc _ ≤ ∫⁻ u, ((Ici d).indicator Ke u + (Ici d).indicator Ke (-u)) := lintegral_mono hpt
    _ = (∫⁻ u, (Ici d).indicator Ke u) + ∫⁻ u, (Ici d).indicator Ke (-u) := lintegral_add_left mi _
    _ = ENNReal.ofReal (2 * rh d) + ENNReal.ofReal (2 * rh d) := by
        rw [lintegral_neg_eq_self (fun u => (Ici d).indicator Ke u), lintegral_indicator measurableSet_Ici,
          tail_l d hd]
    _ = ENNReal.ofReal (4 * rh d) := by
        rw [← ENNReal.ofReal_add (by have := rh_nonneg d; positivity) (by have := rh_nonneg d; positivity)]
        ring_nf

/-- tail of the kernel over a set at distance `≥ d` from `s` -/
lemma tailS (s d : ℝ) (hd : 0 ≤ d) (S : Set ℝ) (hS : ∀ t ∈ S, d ≤ |s - t|) :
    ∫⁻ t in S, Ke (s - t) ≤ ENNReal.ofReal (4 * rh d) := by
  calc ∫⁻ t in S, Ke (s - t) ≤ ∫⁻ t in S, {u : ℝ | d ≤ |u|}.indicator Ke (s - t) := by
        refine setLIntegral_mono ((Ke_meas.indicator (measurableSet_le measurable_const
          measurable_abs)).comp (measurable_const.sub measurable_id)) fun t ht => ?_
        rw [indicator_of_mem (show s - t ∈ {u : ℝ | d ≤ |u|} from hS t ht)]
    _ ≤ ∫⁻ t, {u : ℝ | d ≤ |u|}.indicator Ke (s - t) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ u, {u : ℝ | d ≤ |u|}.indicator Ke u := lintegral_sub_left_eq_self _ s
    _ ≤ _ := tail2 d hd

lemma mlm {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by gcongr

lemma Ke_tot : ∫⁻ u, Ke u ≤ ENNReal.ofReal 4 := by
  have := tail2 0 le_rfl
  have hs : {u : ℝ | (0:ℝ) ≤ |u|} = univ := eq_univ_of_forall fun u => abs_nonneg u
  rw [hs, indicator_univ] at this
  simpa [rh] using this

lemma Ke_tot_t (t : ℝ) : ∫⁻ s, Ke (s - t) ≤ ENNReal.ofReal 4 := by
  rw [lintegral_sub_right_eq_self (fun u => Ke u) t]; exact Ke_tot

lemma L0 (t b : ℝ) :
    ∫⁻ s, Ke (s - t) * ENNReal.ofReal (rh (s - b)) ≤ ENNReal.ofReal (16 * rh (t - b)) := by
  set D := |t - b| / 2 with hDdef
  have hD : 0 ≤ D := by positivity
  have hpt : ∀ s, Ke (s - t) * ENNReal.ofReal (rh (s - b)) ≤
      ENNReal.ofReal (2 * rh (t - b)) * Ke (s - t) + {u : ℝ | D ≤ |u|}.indicator Ke (s - t) := by
    intro s
    by_cases hs : D ≤ |s - b|
    · have h2 : rh (s - b) ≤ 2 * rh (t - b) :=
        le_trans (rh_anti (by rw [abs_of_nonneg hD]; exact hs)) (rh_half _)
      calc _ ≤ ENNReal.ofReal (2 * rh (t - b)) * Ke (s - t) := by
            rw [mul_comm]; gcongr
        _ ≤ _ := le_self_add
    · have h1 : D ≤ |s - t| := by
        push Not at hs
        have := abs_sub_abs_le_abs_sub (t - b) (s - b)
        rw [show t - b - (s - b) = -(s - t) by ring, abs_neg] at this
        rw [hDdef] at hs ⊢; linarith
      rw [indicator_of_mem (show s - t ∈ {u : ℝ | D ≤ |u|} from h1)]
      calc _ ≤ Ke (s - t) * 1 :=
            mlm (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (rh_le_one _)) _
        _ = Ke (s - t) := mul_one _
        _ ≤ _ := le_add_self
  have mi : Measurable fun s : ℝ => {u : ℝ | D ≤ |u|}.indicator Ke (s - t) :=
    (Ke_meas.indicator (measurableSet_le measurable_const measurable_abs)).comp
      (measurable_id.sub measurable_const)
  have r0 := rh_nonneg (t - b)
  calc _ ≤ ∫⁻ s, (ENNReal.ofReal (2 * rh (t - b)) * Ke (s - t) + {u : ℝ | D ≤ |u|}.indicator Ke (s - t)) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (2 * rh (t - b)) * (∫⁻ s, Ke (s - t)) + ∫⁻ s, {u : ℝ | D ≤ |u|}.indicator Ke (s - t) := by
        rw [lintegral_add_right _ mi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * rh (t - b)) * ENNReal.ofReal 4 + ENNReal.ofReal (4 * rh D) := by
        refine add_le_add (mlm (Ke_tot_t t) _) ?_
        rw [lintegral_sub_right_eq_self (fun u => {u : ℝ | D ≤ |u|}.indicator Ke u) t]; exact tail2 D hD
    _ ≤ ENNReal.ofReal (2 * rh (t - b)) * ENNReal.ofReal 4 + ENNReal.ofReal (8 * rh (t - b)) := by
        refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
        have := rh_half (t - b); rw [← hDdef] at this; linarith
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf


lemma om_cont (A : ℝ) : Continuous (om A) :=
  (rh_cont.comp (continuous_id.sub continuous_const)).add (rh_cont.comp (continuous_id.add continuous_const))

lemma rh_min (a c : ℝ) : rh (min |a| |c|) ≤ rh a + rh c := by
  have ha : rh |a| = rh a := by simp [rh]
  have hc : rh |c| = rh c := by simp [rh]
  rcases min_choice |a| |c| with h | h <;> rw [h]
  · rw [ha]; linarith [rh_nonneg c]
  · rw [hc]; linarith [rh_nonneg a]

lemma tailOm (A s : ℝ) (S : Set ℝ) (hS : ∀ t ∈ S, min |s - A| |s + A| ≤ |s - t|) :
    ∫⁻ t in S, Ke (s - t) ≤ ENNReal.ofReal (4 * om A s) :=
  (tailS s _ (le_min (abs_nonneg _) (abs_nonneg _)) S hS).trans
    (ENNReal.ofReal_le_ofReal (by have := rh_min (s - A) (s + A); unfold om; linarith))

lemma L1a (A s : ℝ) (hs : s ∈ Icc (-A) A) :
    ∫⁻ t in (Icc (-A) A)ᶜ, Ke (s - t) ≤ ENNReal.ofReal (4 * om A s) :=
  tailOm A s _ fun t ht => by
    simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
    obtain ⟨h1, h2⟩ := hs
    rcases ht with h | h
    · exact (min_le_right _ _).trans (by
        rw [abs_of_nonneg (by linarith : 0 ≤ s + A), abs_of_nonneg (by linarith : 0 ≤ s - t)]; linarith)
    · exact (min_le_left _ _).trans (by
        rw [abs_of_nonpos (by linarith : s - A ≤ 0), abs_of_nonpos (by linarith : s - t ≤ 0)]; linarith)

lemma L1b (A s : ℝ) (hs : s ∉ Icc (-A) A) :
    ∫⁻ t in Icc (-A) A, Ke (s - t) ≤ ENNReal.ofReal (4 * om A s) :=
  tailOm A s _ fun t ht => by
    simp only [mem_Icc, not_and_or, not_le] at hs
    obtain ⟨h1, h2⟩ := ht
    rcases hs with h | h
    · exact (min_le_right _ _).trans (by
        rw [abs_of_neg (by linarith : s + A < 0), abs_of_nonpos (by linarith : s - t ≤ 0)]; linarith)
    · exact (min_le_left _ _).trans (by
        rw [abs_of_pos (by linarith : 0 < s - A), abs_of_nonneg (by linarith : 0 ≤ s - t)]; linarith)

lemma L0om (A t : ℝ) :
    ∫⁻ s, Ke (s - t) * ENNReal.ofReal (om A s) ≤ ENNReal.ofReal (16 * om A t) := by
  have m1 : Measurable fun s : ℝ => Ke (s - t) * ENNReal.ofReal (rh (s - A)) :=
    (Ke_meas.comp (measurable_id.sub measurable_const)).mul
      (ENNReal.measurable_ofReal.comp (rh_cont.measurable.comp (measurable_id.sub measurable_const)))
  calc _ = ∫⁻ s, (Ke (s - t) * ENNReal.ofReal (rh (s - A)) + Ke (s - t) * ENNReal.ofReal (rh (s - -A))) := by
        congr 1; funext s
        rw [om, ENNReal.ofReal_add (rh_nonneg _) (rh_nonneg _), mul_add, sub_neg_eq_add]
    _ = (∫⁻ s, Ke (s - t) * ENNReal.ofReal (rh (s - A))) + ∫⁻ s, Ke (s - t) * ENNReal.ofReal (rh (s - -A)) :=
        lintegral_add_left m1 _
    _ ≤ ENNReal.ofReal (16 * rh (t - A)) + ENNReal.ofReal (16 * rh (t - -A)) := add_le_add (L0 t A) (L0 t (-A))
    _ = _ := by
        have := rh_nonneg (t - A); have := rh_nonneg (t - -A)
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), om, sub_neg_eq_add]; ring_nf

/-- weighted Cauchy–Schwarz in `ℝ≥0∞` -/
lemma WCS {α : Type*} [MeasurableSpace α] (μ : Measure α) (k h : α → ℝ≥0∞)
    (hk : AEMeasurable k μ) (hh : AEMeasurable h μ) :
    (∫⁻ a, k a * h a ∂μ) ^ 2 ≤ (∫⁻ a, k a ∂μ) * ∫⁻ a, k a * h a ^ 2 ∂μ := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun a => k a ^ (1/2:ℝ)) (g := fun a => k a ^ (1/2:ℝ) * h a) (hk.pow_const _) ((hk.pow_const _).mul hh)
  have sq : ∀ x : ℝ≥0∞, x ^ (1/2:ℝ) * x ^ (1/2:ℝ) = x := fun x => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  have e1 : ∀ a, ((fun a => k a ^ (1/2:ℝ)) * fun a => k a ^ (1/2:ℝ) * h a) a = k a * h a := fun a => by
    simp only [Pi.mul_apply]; rw [← mul_assoc, sq]
  have e2 : ∀ a, (k a ^ (1/2:ℝ)) ^ (2:ℝ) = k a := fun a => by
    rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ a, (k a ^ (1/2:ℝ) * h a) ^ (2:ℝ) = k a * h a ^ 2 := fun a => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, ENNReal.rpow_two]
  simp only [e1, e2, e3] at H
  calc _ ≤ ((∫⁻ a, k a ∂μ) ^ (1/2:ℝ) * (∫⁻ a, k a * h a ^ 2 ∂μ) ^ (1/2:ℝ)) ^ 2 := pow_le_pow_left₀ bot_le H 2
    _ = _ := by rw [mul_pow, pow_two, pow_two, sq, sq]

end RLG

end

section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG

lemma Ke_meas_s (s : ℝ) : Measurable fun t => Ke (s - t) := Ke_meas.comp (measurable_const.sub measurable_id)
lemma Ke_meas_t (t : ℝ) : Measurable fun s => Ke (s - t) := Ke_meas.comp (measurable_id.sub measurable_const)

/-- Schur-type `L²` bound for the kernel operator. -/
lemma QL2 (P Q : Set ℝ) (hP : MeasurableSet P) (g W : ℝ → ℝ≥0∞) (hg : Measurable g) (hW : Measurable W)
    (c₁ c₂ : ℝ≥0∞) (h1 : ∀ s ∈ P, ∫⁻ t in Q, Ke (s - t) ≤ c₁ * W s)
    (h2 : ∀ t, ∫⁻ s, W s * Ke (s - t) ≤ c₂ * W t) :
    ∫⁻ s in P, (∫⁻ t in Q, Ke (s - t) * g t) ^ 2 ≤ c₁ * c₂ * ∫⁻ t in Q, g t ^ 2 * W t := by
  have hJ : Measurable (Function.uncurry fun s t : ℝ => W s * Ke (s - t) * g t ^ 2) :=
    ((hW.comp measurable_fst).mul (Ke_meas.comp (measurable_fst.sub measurable_snd))).mul
      ((hg.comp measurable_snd).pow_const 2)
  calc _ ≤ ∫⁻ s in P, c₁ * W s * ∫⁻ t in Q, Ke (s - t) * g t ^ 2 := by
        refine setLIntegral_mono' hP fun s hs => ?_
        refine (WCS _ _ _ (Ke_meas_s s).aemeasurable hg.aemeasurable).trans ?_
        gcongr; exact h1 s hs
    _ ≤ ∫⁻ s, c₁ * ∫⁻ t in Q, W s * Ke (s - t) * g t ^ 2 := by
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun s => le_of_eq ?_)
        rw [mul_assoc, ← lintegral_const_mul _ (show Measurable fun t => Ke (s - t) * g t ^ 2 from
          (Ke_meas_s s).mul (hg.pow_const 2))]
        simp only [mul_assoc]
    _ = c₁ * ∫⁻ t in Q, ∫⁻ s, W s * Ke (s - t) * g t ^ 2 := by
        rw [lintegral_const_mul _ hJ.lintegral_prod_right, lintegral_lintegral_swap hJ.aemeasurable]
    _ ≤ c₁ * ∫⁻ t in Q, c₂ * W t * g t ^ 2 := by
        refine mlm (lintegral_mono fun t => ?_) _
        rw [lintegral_mul_const _ (show Measurable fun s => W s * Ke (s - t) from hW.mul (Ke_meas_t t))]
        gcongr; exact h2 t
    _ = _ := by
        have e : ∀ t, c₂ * W t * g t ^ 2 = c₂ * (g t ^ 2 * W t) := fun t => by ring
        simp_rw [e]
        rw [lintegral_const_mul _ (show Measurable fun t => g t ^ 2 * W t from (hg.pow_const 2).mul hW), mul_assoc]

/-- Young-type bound: `‖κ * g‖₂² ≤ 16 ‖g‖₂²`. -/
lemma Yg (Q : Set ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ s, (∫⁻ t in Q, Ke (s - t) * g t) ^ 2 ≤ 16 * ∫⁻ t in Q, g t ^ 2 := by
  have h := QL2 univ Q MeasurableSet.univ g (fun _ => 1) hg measurable_const 4 4
    (fun s _ => by
      rw [mul_one]
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_sub_left_eq_self (fun u => Ke u) s]
      exact Ke_tot.trans (by norm_num))
    (fun t => by
      simp only [one_mul, mul_one]
      rw [lintegral_sub_right_eq_self (fun u => Ke u) t]
      exact Ke_tot.trans (by norm_num))
  simp only [Measure.restrict_univ, mul_one] at h
  exact h.trans (le_of_eq (by norm_num))

end RLG

end

section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG

lemma amgm (x y c : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤) : x * y ≤ c * x ^ 2 + c⁻¹ * y ^ 2 := by
  by_cases h : x ≤ c⁻¹ * y
  · calc x * y ≤ c⁻¹ * y * y := by gcongr
      _ = c⁻¹ * y ^ 2 := by ring
      _ ≤ _ := le_add_self
  · push Not at h
    have hy : y ≤ c * x := by
      calc y = c * (c⁻¹ * y) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
        _ ≤ c * x := by gcongr
    calc x * y ≤ x * (c * x) := by gcongr
      _ = c * x ^ 2 := by ring
      _ ≤ _ := le_self_add

lemma ofReal4 (x : ℝ) : ENNReal.ofReal (4 * x) = 4 * ENNReal.ofReal x := by
  rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
lemma ofReal16 (x : ℝ) : ENNReal.ofReal (16 * x) = 16 * ENNReal.ofReal x := by
  rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

lemma W_meas (A : ℝ) : Measurable fun t => ENNReal.ofReal (om A t) :=
  ENNReal.measurable_ofReal.comp (om_cont A).measurable

lemma h2om (A t : ℝ) : ∫⁻ s, ENNReal.ofReal (om A s) * Ke (s - t) ≤ 16 * ENNReal.ofReal (om A t) := by
  rw [← ofReal16]; simp_rw [mul_comm (ENNReal.ofReal (om A _))]; exact L0om A t

/-- `T₁ ≤ 64 ∫_I g² ω_A` -/
lemma B1 (g : ℝ → ℝ≥0∞) (hg : Measurable g) (A : ℝ) :
    ∫⁻ s in (Icc (-A) A)ᶜ, (∫⁻ t in Icc (-A) A, Ke (s - t) * g t) ^ 2 ≤
      64 * ∫⁻ t in Icc (-A) A, g t ^ 2 * ENNReal.ofReal (om A t) := by
  have := QL2 (Icc (-A) A)ᶜ (Icc (-A) A) measurableSet_Icc.compl g _ hg (W_meas A) 4 16
    (fun s hs => by rw [← ofReal4]; exact L1b A s hs) (h2om A)
  exact this.trans (le_of_eq (by norm_num))

lemma split_e (g : ℝ → ℝ≥0∞) (M : ℝ) (hgM : ∀ t, g t ≤ ENNReal.ofReal M) (N A : ℝ) (hN : 0 < N)
    (hA : A ≤ 2 * N) (s : ℝ) (hs : s ∈ Icc (-A) A) (S : Set ℝ) :
    ∫⁻ t in S, Ke (s - t) * g t ≤ (∫⁻ t in S ∩ Icc (-(3 * N)) (3 * N), Ke (s - t) * g t) +
      ENNReal.ofReal M * ENNReal.ofReal (4 * rh N) := by
  set J := Icc (-(3 * N)) (3 * N)
  have hS : ∀ t ∈ Jᶜ, N ≤ |s - t| := fun t ht => by
    simp only [J, mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
    obtain ⟨h1, h2⟩ := hs
    rcases ht with h | h
    · exact le_abs.mpr (Or.inl (by linarith))
    · exact le_abs.mpr (Or.inr (by linarith))
  calc _ ≤ ∫⁻ t in (S ∩ J) ∪ Jᶜ, Ke (s - t) * g t := lintegral_mono_set fun t ht => by
        by_cases h : t ∈ J
        · exact Or.inl ⟨ht, h⟩
        · exact Or.inr h
    _ ≤ (∫⁻ t in S ∩ J, Ke (s - t) * g t) + ∫⁻ t in Jᶜ, Ke (s - t) * g t := lintegral_union_le _ _ _
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        calc ∫⁻ t in Jᶜ, Ke (s - t) * g t ≤ ∫⁻ t in Jᶜ, Ke (s - t) * ENNReal.ofReal M :=
              lintegral_mono fun t => by gcongr; exact hgM t
          _ = (∫⁻ t in Jᶜ, Ke (s - t)) * ENNReal.ofReal M := lintegral_mul_const _ (Ke_meas_s s)
          _ ≤ ENNReal.ofReal (4 * rh N) * ENNReal.ofReal M := by
              gcongr; exact tailS s N hN.le _ hS
          _ = _ := mul_comm _ _

/-- `T₂` bound for `A ∈ [N, 2N]`, `R = 3N`. -/
lemma B2 (g : ℝ → ℝ≥0∞) (hg : Measurable g) (M : ℝ) (hgM : ∀ t, g t ≤ ENNReal.ofReal M)
    (N A : ℝ) (hN : 0 < N) (hA : A ≤ 2 * N) (c d : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hd0 : d ≠ 0) (hdt : d ≠ ⊤) :
    ∫⁻ s in Icc (-A) A, (∫⁻ t in (Icc (-A) A)ᶜ, Ke (s - t) * g t) * ∫⁻ t, Ke (s - t) * g t ≤
      c * 64 * (∫⁻ t in Icc (-(3 * N)) (3 * N), g t ^ 2 * ENNReal.ofReal (om A t)) +
      c⁻¹ * 16 * (∫⁻ t in Icc (-(3 * N)) (3 * N), g t ^ 2) +
      d * ENNReal.ofReal (6 * N) * (∫⁻ t in Icc (-(3 * N)) (3 * N), g t ^ 2) +
      d⁻¹ * (8 * (ENNReal.ofReal M * ENNReal.ofReal (4 * rh N))) ^ 2 +
      (ENNReal.ofReal M * ENNReal.ofReal (4 * rh N)) ^ 2 * ENNReal.ofReal (2 * A) := by
  set I := Icc (-A) A
  set J := Icc (-(3 * N)) (3 * N)
  set e := ENNReal.ofReal M * ENNReal.ofReal (4 * rh N)
  have mJ : Measurable (Function.uncurry fun s t : ℝ => Ke (s - t) * g t) :=
    (Ke_meas.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
  set r1 := fun s => ∫⁻ t in Iᶜ ∩ J, Ke (s - t) * g t with hr1
  set G1 := fun s => ∫⁻ t in J, Ke (s - t) * g t with hG1
  have mr1 : Measurable r1 := mJ.lintegral_prod_right
  have mG1 : Measurable G1 := mJ.lintegral_prod_right
  have hpt : ∀ s ∈ I, (∫⁻ t in Iᶜ, Ke (s - t) * g t) * ∫⁻ t, Ke (s - t) * g t ≤
      c * r1 s ^ 2 + c⁻¹ * G1 s ^ 2 + 2 * e * G1 s + e ^ 2 := fun s hs => by
    have h1 := split_e g M hgM N A hN hA s hs Iᶜ
    have t1 : r1 s = ∫⁻ t in Iᶜ ∩ Icc (-(3 * N)) (3 * N), Ke (s - t) * g t := rfl
    have t2 : e = ENNReal.ofReal M * ENNReal.ofReal (4 * rh N) := rfl
    rw [← t1, ← t2] at h1
    have h2 : ∫⁻ t, Ke (s - t) * g t ≤ G1 s + e := by
      have := split_e g M hgM N A hN hA s hs univ
      rw [Measure.restrict_univ, univ_inter, ← t2] at this; exact this
    have h3 : r1 s ≤ G1 s := lintegral_mono_set inter_subset_right
    calc _ ≤ (r1 s + e) * (G1 s + e) := mul_le_mul' h1 h2
      _ = r1 s * G1 s + (r1 s * e + e * G1 s) + e ^ 2 := by ring
      _ ≤ (c * r1 s ^ 2 + c⁻¹ * G1 s ^ 2) + (G1 s * e + e * G1 s) + e ^ 2 := by
          gcongr
          exact amgm _ _ c hc0 hct
      _ = _ := by ring
  -- the four pieces
  have q1 : ∫⁻ s in I, r1 s ^ 2 ≤ 64 * ∫⁻ t in J, g t ^ 2 * ENNReal.ofReal (om A t) := by
    have := QL2 I (Iᶜ ∩ J) measurableSet_Icc g _ hg (W_meas A) 4 16
      (fun s hs => by
        rw [← ofReal4]
        exact (lintegral_mono_set inter_subset_left).trans (L1a A s hs)) (h2om A)
    refine this.trans ?_
    rw [show (4:ℝ≥0∞) * 16 = 64 by norm_num]
    gcongr
    exact inter_subset_right
  have q2 : ∫⁻ s in I, G1 s ^ 2 ≤ 16 * ∫⁻ t in J, g t ^ 2 :=
    (setLIntegral_le_lintegral _ _).trans (Yg J g hg)
  have q3 : 2 * e * ∫⁻ s in I, G1 s ≤
      d * ENNReal.ofReal (6 * N) * (∫⁻ t in J, g t ^ 2) + d⁻¹ * (8 * e) ^ 2 := by
    have hX : ∫⁻ s in I, G1 s ≤ 4 * ∫⁻ t in J, g t := by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [hG1]; dsimp only
      rw [lintegral_lintegral_swap mJ.aemeasurable, ← lintegral_const_mul _ hg]
      refine lintegral_mono fun t => ?_
      rw [lintegral_mul_const _ (Ke_meas_t t)]
      gcongr
      exact (Ke_tot_t t).trans (by norm_num)
    have hX2 : (∫⁻ t in J, g t) ^ 2 ≤ ENNReal.ofReal (6 * N) * ∫⁻ t in J, g t ^ 2 := by
      have := WCS (volume.restrict J) (fun _ => 1) g aemeasurable_const hg.aemeasurable
      have hv : volume J = ENNReal.ofReal (6 * N) := by
        simp only [J, Real.volume_Icc]; congr 1; ring
      simp only [one_mul, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, hv] at this
      exact this
    calc 2 * e * ∫⁻ s in I, G1 s ≤ 2 * e * (4 * ∫⁻ t in J, g t) := by gcongr
      _ = (∫⁻ t in J, g t) * (8 * e) := by ring
      _ ≤ d * (∫⁻ t in J, g t) ^ 2 + d⁻¹ * (8 * e) ^ 2 := amgm _ _ d hd0 hdt
      _ ≤ _ := add_le_add (by rw [mul_assoc]; exact mlm hX2 d) le_rfl
  have mI : MeasurableSet I := measurableSet_Icc
  calc _ ≤ ∫⁻ s in I, (c * r1 s ^ 2 + c⁻¹ * G1 s ^ 2 + 2 * e * G1 s + e ^ 2) :=
        setLIntegral_mono' mI hpt
    _ = c * (∫⁻ s in I, r1 s ^ 2) + c⁻¹ * (∫⁻ s in I, G1 s ^ 2) + 2 * e * (∫⁻ s in I, G1 s) +
          e ^ 2 * ENNReal.ofReal (2 * A) := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (mG1.const_mul _),
          lintegral_add_right _ ((mG1.pow_const 2).const_mul _),
          lintegral_const_mul _ (mr1.pow_const 2), lintegral_const_mul _ (mG1.pow_const 2),
          lintegral_const_mul _ mG1, setLIntegral_const, Real.volume_Icc]
        rw [show A - -A = 2 * A by ring]
    _ ≤ c * (64 * ∫⁻ t in J, g t ^ 2 * ENNReal.ofReal (om A t)) + c⁻¹ * (16 * ∫⁻ t in J, g t ^ 2) +
          (d * ENNReal.ofReal (6 * N) * (∫⁻ t in J, g t ^ 2) + d⁻¹ * (8 * e) ^ 2) +
          e ^ 2 * ENNReal.ofReal (2 * A) := by
        gcongr
    _ = _ := by ring

end RLG

end

section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG


lemma aa_mono (g : ℝ → ℝ≥0∞) {A B : ℝ} (h : A ≤ B) : aa g A ≤ aa g B :=
  lintegral_mono_set (Icc_subset_Icc (by linarith) h)

lemma om2_cont : Continuous fun p : ℝ × ℝ => om p.1 p.2 :=
  (rh_cont.comp (continuous_snd.sub continuous_fst)).add (rh_cont.comp (continuous_snd.add continuous_fst))

lemma rh_sq (N : ℝ) (hN : 0 ≤ N) : N * rh N ^ 2 ≤ 1 := by
  have h0 : 0 < 1 + N := by linarith
  have e : rh N ^ 2 = (1 + N)⁻¹ := by
    unfold rh; rw [abs_of_nonneg hN, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num [Real.rpow_neg_one]
  rw [e, ← div_eq_mul_inv, div_le_one h0]; linarith

lemma rh_tend : Tendsto rh atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => 1 + |u|) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 (tendsto_abs_atTop_atTop.comp tendsto_id)
  exact (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).comp h1

lemma Cinv (C : ℝ≥0∞) (k : ℝ≥0∞) (hk0 : k ≠ 0) (hkt : k ≠ ⊤) : C * (k * (C + 1))⁻¹ ≤ k⁻¹ := by
  rw [ENNReal.mul_inv (Or.inl hk0) (Or.inl hkt)]
  have h1 : C * (C + 1)⁻¹ ≤ 1 := by
    by_cases hC : C = ⊤
    · simp [hC]
    calc C * (C + 1)⁻¹ ≤ (C + 1) * (C + 1)⁻¹ := by gcongr; exact le_self_add
      _ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp [hC])
  calc C * (k⁻¹ * (C + 1)⁻¹) = k⁻¹ * (C * (C + 1)⁻¹) := by ring
    _ ≤ k⁻¹ * 1 := by gcongr
    _ = k⁻¹ := mul_one _

lemma avg_rh (c L N : ℝ) (hL : 0 ≤ L) (hN : 0 ≤ N) :
    ∫⁻ A in Icc N (2 * N), ENNReal.ofReal (rh (A - c)) ≤
      ENNReal.ofReal (2 * L) + ENNReal.ofReal (rh L) * ENNReal.ofReal N := by
  have hpt : ∀ A, ENNReal.ofReal (rh (A - c)) ≤
      (Icc (c - L) (c + L)).indicator 1 A + ENNReal.ofReal (rh L) := fun A => by
    by_cases h : A ∈ Icc (c - L) (c + L)
    · rw [indicator_of_mem h, Pi.one_apply]
      calc ENNReal.ofReal (rh (A - c)) ≤ 1 := by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (rh_le_one _)
        _ ≤ _ := le_self_add
    · rw [indicator_of_notMem h, zero_add]
      refine ENNReal.ofReal_le_ofReal (rh_anti ?_)
      simp only [mem_Icc, not_and_or, not_le] at h
      rw [abs_of_nonneg hL]
      rcases h with h | h
      · exact le_abs.mpr (Or.inr (by linarith))
      · exact le_abs.mpr (Or.inl (by linarith))
  calc _ ≤ ∫⁻ A in Icc N (2 * N), ((Icc (c - L) (c + L)).indicator 1 A + ENNReal.ofReal (rh L)) :=
        lintegral_mono hpt
    _ = (∫⁻ A in Icc N (2 * N), (Icc (c - L) (c + L)).indicator 1 A) +
          ENNReal.ofReal (rh L) * ENNReal.ofReal N := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc, mul_comm]
        congr 3; ring
    _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
        rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]; congr 1; ring

lemma avg_om (t L N : ℝ) (hL : 0 ≤ L) (hN : 0 ≤ N) :
    ∫⁻ A in Icc N (2 * N), ENNReal.ofReal (om A t) ≤
      2 * (ENNReal.ofReal (2 * L) + ENNReal.ofReal (rh L) * ENNReal.ofReal N) := by
  have e : ∀ A, ENNReal.ofReal (om A t) = ENNReal.ofReal (rh (A - t)) + ENNReal.ofReal (rh (A - -t)) :=
    fun A => by
      rw [om, ENNReal.ofReal_add (rh_nonneg _) (rh_nonneg _), ← rh_neg (t - A), sub_neg_eq_add,
        add_comm A t, neg_sub]
  simp_rw [e]
  rw [lintegral_add_left (show Measurable fun A => ENNReal.ofReal (rh (A - t)) from
    ENNReal.measurable_ofReal.comp (rh_cont.measurable.comp (measurable_id.sub measurable_const)))]
  rw [two_mul (_ + _)]
  exact add_le_add (avg_rh t L N hL hN) (avg_rh (-t) L N hL hN)

end RLG

end

section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG

lemma stepA (g : ℝ → ℝ≥0∞) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M) (hgM : ∀ t, g t ≤ ENNReal.ofReal M)
    (C E : ℝ≥0∞) (N A : ℝ) (hN : 0 < N) (hA1 : N ≤ A) (hA2 : A ≤ 2 * N)
    (H : aa g A ≤ C * T1 g A + C * T2 g A + E) (c δ : ℝ≥0∞) (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (hδ0 : δ ≠ 0) (hδt : δ ≠ ⊤) :
    aa g A ≤ C * (64 + 64 * c) * (∫⁻ t in Icc (-(3 * N)) (3 * N), g t ^ 2 * ENNReal.ofReal (om A t)) +
      (C * (c⁻¹ * 16) + C * δ) * aa g (3 * N) +
      C * (δ⁻¹ * 64 * ENNReal.ofReal (96 * M ^ 2) + ENNReal.ofReal (64 * M ^ 2)) + E := by
  set J := Icc (-(3 * N)) (3 * N)
  set X := ∫⁻ t in J, g t ^ 2 * ENNReal.ofReal (om A t)
  set e := ENNReal.ofReal M * ENNReal.ofReal (4 * rh N) with he
  have h6 : ENNReal.ofReal (6 * N) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  set d := δ * (ENNReal.ofReal (6 * N))⁻¹
  have hd0 : d ≠ 0 := mul_ne_zero hδ0 (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
  have hdt : d ≠ ⊤ := ENNReal.mul_ne_top hδt (ENNReal.inv_ne_top.2 h6)
  have hd6 : d * ENNReal.ofReal (6 * N) = δ := by
    rw [mul_assoc, ENNReal.inv_mul_cancel h6 ENNReal.ofReal_ne_top, mul_one]
  have hdi : d⁻¹ = δ⁻¹ * ENNReal.ofReal (6 * N) := by
    rw [ENNReal.mul_inv (Or.inl hδ0) (Or.inl hδt), inv_inv]
  have hT1 : T1 g A ≤ 64 * X := by
    refine (B1 g hg A).trans (mlm (lintegral_mono_set (Icc_subset_Icc ?_ ?_)) 64)
    · linarith
    · linarith
  have hT2 := B2 g hg M hgM N A hN hA2 c d hc0 hct hd0 hdt
  rw [hd6] at hT2
  have hT2' : T2 g A ≤ c * 64 * X + c⁻¹ * 16 * aa g (3 * N) + δ * aa g (3 * N) +
      (d⁻¹ * (8 * e) ^ 2 + e ^ 2 * ENNReal.ofReal (2 * A)) := by
    refine hT2.trans (le_of_eq ?_); simp only [aa]; ring
  have he2 : e ^ 2 = ENNReal.ofReal ((M * (4 * rh N)) ^ 2) := by
    rw [he, ← ENNReal.ofReal_mul hM, ENNReal.ofReal_pow (by have := rh_nonneg N; positivity)]
  have hr := rh_sq N hN.le
  have hrest : d⁻¹ * (8 * e) ^ 2 + e ^ 2 * ENNReal.ofReal (2 * A) ≤
      δ⁻¹ * 64 * ENNReal.ofReal (96 * M ^ 2) + ENNReal.ofReal (64 * M ^ 2) := by
    have q1 : d⁻¹ * (8 * e) ^ 2 = δ⁻¹ * 64 * (ENNReal.ofReal (6 * N) * e ^ 2) := by rw [hdi]; ring
    rw [q1, he2, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    refine add_le_add (mlm (ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg M)])) _) (ENNReal.ofReal_le_ofReal ?_)
    have : (M * (4 * rh N)) ^ 2 * (2 * A) ≤ (M * (4 * rh N)) ^ 2 * (2 * (2 * N)) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg M)]
  calc aa g A ≤ C * T1 g A + C * T2 g A + E := H
    _ ≤ C * (64 * X) + C * (c * 64 * X + c⁻¹ * 16 * aa g (3 * N) + δ * aa g (3 * N) +
          (d⁻¹ * (8 * e) ^ 2 + e ^ 2 * ENNReal.ofReal (2 * A))) + E := by gcongr
    _ ≤ C * (64 * X) + C * (c * 64 * X + c⁻¹ * 16 * aa g (3 * N) + δ * aa g (3 * N) +
          (δ⁻¹ * 64 * ENNReal.ofReal (96 * M ^ 2) + ENNReal.ofReal (64 * M ^ 2))) + E := by gcongr
    _ = _ := by ring

lemma inv16 (Y : ℝ≥0∞) : (16 * Y)⁻¹ * 16 = Y⁻¹ := by
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- averaging over `A ∈ [N, 2N]` -/
lemma avg_step (g : ℝ → ℝ≥0∞) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M)
    (hgM : ∀ t, g t ≤ ENNReal.ofReal M) (C E : ℝ≥0∞) (hC : C ≠ ⊤) (hE : E ≠ ⊤) (A0 : ℝ)
    (H : ∀ A, A0 < A → aa g A ≤ C * T1 g A + C * T2 g A + E) :
    ∃ N₁ : ℝ, 0 < N₁ ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ N, N₁ ≤ N →
      aa g N ≤ (32⁻¹ + 32⁻¹ + (32⁻¹ + 32⁻¹)) * aa g (3 * N) + K := by
  have hC1 : C + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hC, ENNReal.one_ne_top⟩
  have hC10 : C + 1 ≠ 0 := by simp
  set c : ℝ≥0∞ := 16 * (32 * (C + 1))
  set δ : ℝ≥0∞ := (32 * (C + 1))⁻¹
  have h32t : 32 * (C + 1) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hC1
  have h320 : 32 * (C + 1) ≠ 0 := mul_ne_zero (by norm_num) hC10
  have hc0 : c ≠ 0 := mul_ne_zero (by norm_num) h320
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) h32t
  have hδ0 : δ ≠ 0 := ENNReal.inv_ne_zero.2 h32t
  have hδt : δ ≠ ⊤ := ENNReal.inv_ne_top.2 h320
  have hcb : C * (c⁻¹ * 16) ≤ 32⁻¹ := by rw [inv16]; exact Cinv C 32 (by norm_num) (by norm_num)
  have hδb : C * δ ≤ 32⁻¹ := Cinv C 32 (by norm_num) (by norm_num)
  set Q : ℝ≥0∞ := C * (64 + 64 * c)
  have hQ : Q ≠ ⊤ := ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2 ⟨by norm_num, ENNReal.mul_ne_top (by norm_num) hct⟩)
  have h2Q : 2 * Q ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hQ
  -- choose `L`
  have hT : Tendsto (fun L => 2 * Q * ENNReal.ofReal (rh L)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal rh_tend) (Or.inr h2Q) (a := 2 * Q)
    simpa using this
  obtain ⟨L, hL⟩ := ((hT.eventually (gt_mem_nhds (ENNReal.inv_pos.2 (by norm_num : (32:ℝ≥0∞) ≠ ⊤)))).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨hLb, hL0⟩ := hL
  set K : ℝ≥0∞ := C * (δ⁻¹ * 64 * ENNReal.ofReal (96 * M ^ 2) + ENNReal.ofReal (64 * M ^ 2)) + E
  have hK : K ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hδ0) (by norm_num)) ENNReal.ofReal_ne_top,
      ENNReal.ofReal_ne_top⟩), hE⟩
  refine ⟨max (A0 + 1) (max 1 (32 * (2 * Q).toReal * (2 * L))), by positivity, K, hK, fun N hN => ?_⟩
  have hNA : A0 + 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNL : 32 * (2 * Q).toReal * (2 * L) ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hN0 : 0 < N := by linarith
  set J := Icc (-(3 * N)) (3 * N)
  set X := fun A => ∫⁻ t in J, g t ^ 2 * ENNReal.ofReal (om A t)
  have hJm : Measurable (Function.uncurry fun A t => g t ^ 2 * ENNReal.ofReal (om A t)) :=
    ((hg.comp measurable_snd).pow_const 2).mul (ENNReal.measurable_ofReal.comp om2_cont.measurable)
  have mX : Measurable X := hJm.lintegral_prod_right
  have hstep : ∀ A ∈ Icc N (2 * N), aa g N ≤ Q * X A + ((32⁻¹ + 32⁻¹) * aa g (3 * N) + K) := by
    intro A hA
    refine (aa_mono g hA.1).trans ((stepA g hg M hM hgM C E N A hN0 hA.1 hA.2
      (H A (by linarith [hA.1])) c δ hc0 hct hδ0 hδt).trans ?_)
    have : (C * (c⁻¹ * 16) + C * δ) * aa g (3 * N) ≤ (32⁻¹ + 32⁻¹) * aa g (3 * N) := by gcongr
    calc _ = Q * X A + (C * (c⁻¹ * 16) + C * δ) * aa g (3 * N) + K := by simp only [X, K, Q]; ring
      _ ≤ Q * X A + (32⁻¹ + 32⁻¹) * aa g (3 * N) + K := by gcongr
      _ = _ := by ring
  have hvol : volume (Icc N (2 * N)) = ENNReal.ofReal N := by rw [Real.volume_Icc]; congr 1; ring
  have hint : ENNReal.ofReal N * aa g N ≤
      Q * (∫⁻ A in Icc N (2 * N), X A) + ((32⁻¹ + 32⁻¹) * aa g (3 * N) + K) * ENNReal.ofReal N := by
    calc ENNReal.ofReal N * aa g N = ∫⁻ A in Icc N (2 * N), aa g N := by
          rw [setLIntegral_const, hvol, mul_comm]
      _ ≤ ∫⁻ A in Icc N (2 * N), (Q * X A + ((32⁻¹ + 32⁻¹) * aa g (3 * N) + K)) :=
          setLIntegral_mono' measurableSet_Icc hstep
      _ = _ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ mX, setLIntegral_const, hvol]
  have hX : ∫⁻ A in Icc N (2 * N), X A ≤
      aa g (3 * N) * (2 * (ENNReal.ofReal (2 * L) + ENNReal.ofReal (rh L) * ENNReal.ofReal N)) := by
    simp only [X]
    rw [lintegral_lintegral_swap hJm.aemeasurable]
    calc _ ≤ ∫⁻ t in J, g t ^ 2 * (2 * (ENNReal.ofReal (2 * L) + ENNReal.ofReal (rh L) * ENNReal.ofReal N)) := by
          refine lintegral_mono fun t => ?_
          rw [lintegral_const_mul _ (show Measurable fun A => ENNReal.ofReal (om A t) from
            ENNReal.measurable_ofReal.comp (om2_cont.measurable.comp (measurable_id.prodMk measurable_const)))]
          gcongr
          exact avg_om t L N hL0 hN0.le
      _ = _ := lintegral_mul_const _ (hg.pow_const 2)
  have hL1 : 2 * Q * ENNReal.ofReal (2 * L) ≤ ENNReal.ofReal N * 32⁻¹ := by
    have h1 : ENNReal.ofReal (32 * (2 * Q).toReal * (2 * L)) = 32 * (2 * Q) * ENNReal.ofReal (2 * L) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal h2Q]
      norm_num
    have k : (32:ℝ≥0∞) * 32⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    calc 2 * Q * ENNReal.ofReal (2 * L) = 2 * Q * ENNReal.ofReal (2 * L) * (32 * 32⁻¹) := by rw [k, mul_one]
      _ = 32 * (2 * Q) * ENNReal.ofReal (2 * L) * 32⁻¹ := by ring
      _ ≤ ENNReal.ofReal N * 32⁻¹ := by rw [← h1]; gcongr
  have hN0' : ENNReal.ofReal N ≠ 0 := (ENNReal.ofReal_pos.2 hN0).ne'
  rw [← ENNReal.mul_le_mul_iff_right hN0' ENNReal.ofReal_ne_top]
  calc ENNReal.ofReal N * aa g N
      ≤ Q * (aa g (3 * N) * (2 * (ENNReal.ofReal (2 * L) + ENNReal.ofReal (rh L) * ENNReal.ofReal N))) +
        ((32⁻¹ + 32⁻¹) * aa g (3 * N) + K) * ENNReal.ofReal N := hint.trans (by gcongr)
    _ = (2 * Q * ENNReal.ofReal (2 * L)) * aa g (3 * N) +
          ENNReal.ofReal N * ((2 * Q * ENNReal.ofReal (rh L)) * aa g (3 * N)) +
          ENNReal.ofReal N * ((32⁻¹ + 32⁻¹) * aa g (3 * N) + K) := by ring
    _ ≤ (ENNReal.ofReal N * 32⁻¹) * aa g (3 * N) + ENNReal.ofReal N * (32⁻¹ * aa g (3 * N)) +
          ENNReal.ofReal N * ((32⁻¹ + 32⁻¹) * aa g (3 * N) + K) := by
        gcongr
    _ = _ := by ring

end RLG

end

section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG

lemma growth (b : ℝ → ℝ) (hb0 : ∀ N, 0 ≤ b N) (B : ℝ) (hlin : ∀ N, 0 ≤ N → b N ≤ B * N)
    (N₁ : ℝ) (hN₁ : 0 < N₁) (k : ℝ) (hk : 0 ≤ k) (hrec : ∀ N, N₁ ≤ N → b N ≤ b (3 * N) / 8 + k) :
    ∀ N, N₁ ≤ N → b N ≤ 2 * k := by
  intro N hN
  by_contra hcon
  push Not at hcon
  have hN0 : 0 < N := by linarith
  have key : ∀ n : ℕ, (4:ℝ) ^ n * b N ≤ b (3 ^ n * N) ∧ 2 * k < b (3 ^ n * N) := by
    intro n
    induction n with
    | zero => simp [hcon]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have hx : N₁ ≤ 3 ^ n * N := le_trans hN (le_mul_of_one_le_left hN0.le (one_le_pow₀ (by norm_num)))
      have hr := hrec _ hx
      rw [show 3 * (3 ^ n * N) = 3 ^ (n + 1) * N by ring] at hr
      have h3 : 4 * b (3 ^ n * N) ≤ b (3 ^ (n + 1) * N) := by linarith
      refine ⟨?_, ?_⟩
      · rw [pow_succ]; nlinarith
      · linarith [hb0 (3 ^ n * N)]
  have hbpos : 0 < b N := by linarith
  obtain ⟨n, hn⟩ := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 4 / 3 by norm_num)).eventually
    (eventually_gt_atTop (B * N / b N)) |>.exists
  have h1 := (key n).1
  have h2 := hlin (3 ^ n * N) (by positivity)
  have h3 : (4:ℝ) ^ n = (4 / 3) ^ n * 3 ^ n := by rw [← mul_pow]; norm_num
  rw [div_lt_iff₀ hbpos] at hn
  have h4 : (0:ℝ) < 3 ^ n := by positivity
  nlinarith [mul_lt_mul_of_pos_right hn h4]

lemma lint_bdd (g : ℝ → ℝ≥0∞) (N₁ : ℝ) (B : ℝ≥0∞) (h : ∀ N, N₁ ≤ N → aa g N ≤ B) :
    ∫⁻ t, g t ^ 2 ≤ B := by
  have hU : (⋃ n : ℕ, Icc (-(N₁ + n)) (N₁ + n)) = univ := by
    refine eq_univ_of_forall fun t => mem_iUnion.2 ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (|t| + |N₁|)
    refine ⟨n, ?_, ?_⟩
    · linarith [neg_abs_le t, le_abs_self N₁, neg_abs_le N₁]
    · linarith [le_abs_self t, le_abs_self N₁, neg_abs_le N₁]
  have hd : Directed (· ⊆ ·) fun n : ℕ => Icc (-(N₁ + n)) (N₁ + n) :=
    Monotone.directed_le fun m n hmn => Icc_subset_Icc (by
      have : (m:ℝ) ≤ n := by exact_mod_cast hmn
      linarith) (by
      have : (m:ℝ) ≤ n := by exact_mod_cast hmn
      linarith)
  rw [← Measure.restrict_univ (μ := volume), ← hU, setLIntegral_iUnion_of_directed _ hd]
  exact iSup_le fun n => h _ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

lemma aa_lin (g : ℝ → ℝ≥0∞) (M : ℝ) (hM : 0 ≤ M) (hgM : ∀ t, g t ≤ ENNReal.ofReal M) (N : ℝ) (hN : 0 ≤ N) :
    aa g N ≤ ENNReal.ofReal (M ^ 2 * 2 * N) := by
  unfold aa
  calc _ ≤ ∫⁻ t in Icc (-N) N, ENNReal.ofReal M ^ 2 := lintegral_mono fun t => by gcongr; exact hgM t
    _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_pow, ← ENNReal.ofReal_mul]
        · congr 1; ring
        · positivity
        · exact hM

lemma aa_fin (g : ℝ → ℝ≥0∞) (M : ℝ) (hM : 0 ≤ M) (hgM : ∀ t, g t ≤ ENNReal.ofReal M) (N : ℝ) :
    aa g N ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((aa_mono g (le_abs_self N)).trans (aa_lin g M hM hgM |N| (abs_nonneg N)))

/-- Phase 1: the ENNReal core inequality forces `g ∈ L²`. -/
theorem phase1 (g : ℝ → ℝ≥0∞) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M)
    (hgM : ∀ t, g t ≤ ENNReal.ofReal M) (C E : ℝ≥0∞) (hC : C ≠ ⊤) (hE : E ≠ ⊤) (A0 : ℝ)
    (H : ∀ A, A0 < A → aa g A ≤ C * T1 g A + C * T2 g A + E) :
    ∫⁻ t, g t ^ 2 ≠ ⊤ := by
  obtain ⟨N₁, hN₁, K, hK, hrec⟩ := avg_step g hg M hM hgM C E hC hE A0 H
  have hθt : (32⁻¹ + 32⁻¹ + (32⁻¹ + 32⁻¹) : ℝ≥0∞) ≠ ⊤ := by simp
  have hθ : (32⁻¹ + 32⁻¹ + (32⁻¹ + 32⁻¹) : ℝ≥0∞).toReal = 1 / 8 := by
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp),
      ENNReal.toReal_inv]
    norm_num
  set b := fun N => (aa g N).toReal
  have hrec' : ∀ N, N₁ ≤ N → b N ≤ b (3 * N) / 8 + K.toReal := fun N hN => by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hθt (aa_fin g M hM hgM _), hK⟩)
      (hrec N hN)
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hθt (aa_fin g M hM hgM _)) hK, ENNReal.toReal_mul, hθ] at this
    simp only [b]; linarith
  have hb := growth b (fun _ => ENNReal.toReal_nonneg) (M ^ 2 * 2)
    (fun N hN => ENNReal.toReal_le_of_le_ofReal (by positivity) (aa_lin g M hM hgM N hN))
    N₁ hN₁ K.toReal ENNReal.toReal_nonneg hrec'
  have : ∫⁻ t, g t ^ 2 ≤ ENNReal.ofReal (2 * K.toReal) := lint_bdd g N₁ _ fun N hN => by
    rw [← ENNReal.ofReal_toReal (aa_fin g M hM hgM N)]; exact ENNReal.ofReal_le_ofReal (hb N hN)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this

end RLG

end

section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG

lemma dct0 (F : ℝ → ℝ → ℝ≥0∞) (b f : ℝ → ℝ≥0∞) (hF : ∀ A, Measurable (F A))
    (hb : ∀ A t, F A t ≤ b t) (hbf : ∫⁻ t, b t ≠ ⊤) (hl : ∀ t, Tendsto (fun A => F A t) atTop (𝓝 (f t))) :
    Tendsto (fun A => ∫⁻ t, F A t) atTop (𝓝 (∫⁻ t, f t)) :=
  tendsto_lintegral_filter_of_dominated_convergence b (Eventually.of_forall hF)
    (Eventually.of_forall fun A => ae_of_all _ (hb A)) hbf (ae_of_all _ hl)

lemma om_le_two (A t : ℝ) : om A t ≤ 2 := by
  unfold om; linarith [rh_le_one (t - A), rh_le_one (t + A)]

lemma om_tend (t : ℝ) : Tendsto (fun A => om A t) atTop (𝓝 0) := by
  have h1 : Tendsto (fun A => rh (t - A)) atTop (𝓝 0) := by
    have : Tendsto (fun A : ℝ => A - t) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    refine (rh_tend.comp this).congr fun A => ?_
    simp only [Function.comp]; rw [← rh_neg, neg_sub]
  have h2 : Tendsto (fun A => rh (t + A)) atTop (𝓝 0) := by
    have : Tendsto (fun A : ℝ => t + A) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    exact rh_tend.comp this
  simpa [om] using h1.add h2

lemma memI_ev (t : ℝ) : ∀ᶠ A in atTop, t ∈ Icc (-A) A :=
  (eventually_ge_atTop |t|).mono fun A hA => ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- Phase 2: once `g ∈ L²`, the inequality forces `∫ g² ≤ E`. -/
theorem phase2 (g : ℝ → ℝ≥0∞) (hg : Measurable g) (M : ℝ)
    (hgM : ∀ t, g t ≤ ENNReal.ofReal M) (C E : ℝ≥0∞) (hC : C ≠ ⊤) (A0 : ℝ)
    (H : ∀ A, A0 < A → aa g A ≤ C * T1 g A + C * T2 g A + E) (hS : ∫⁻ t, g t ^ 2 ≠ ⊤) :
    ∫⁻ t, g t ^ 2 ≤ E := by
  set S := ∫⁻ t, g t ^ 2
  have hg2 : Measurable fun t => g t ^ 2 := hg.pow_const 2
  have hgt : ∀ t, g t ^ 2 ≠ ⊤ := fun t =>
    ENNReal.pow_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hgM t))
  have hWm := fun A => W_meas A
  -- limits
  have hY : Tendsto (fun A => ∫⁻ t, g t ^ 2 * ENNReal.ofReal (om A t)) atTop (𝓝 0) := by
    have := dct0 (fun A t => g t ^ 2 * ENNReal.ofReal (om A t)) (fun t => g t ^ 2 * 2) (fun _ => 0)
      (fun A => hg2.mul (hWm A))
      (fun A t => by
        gcongr
        calc ENNReal.ofReal (om A t) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (om_le_two A t)
          _ = 2 := by norm_num)
      (by rw [lintegral_mul_const _ hg2]; exact ENNReal.mul_ne_top hS (by norm_num))
      (fun t => by
        have := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal (om_tend t)) (Or.inr (hgt t)) (a := g t ^ 2)
        simpa using this)
    simpa using this
  have hZ : Tendsto (fun A => ∫⁻ t in (Icc (-A) A)ᶜ, g t ^ 2) atTop (𝓝 0) := by
    have := dct0 (fun A t => (Icc (-A) A)ᶜ.indicator (fun t => g t ^ 2) t) (fun t => g t ^ 2) (fun _ => 0)
      (fun A => hg2.indicator measurableSet_Icc.compl)
      (fun A t => indicator_le_self _ _ t) hS
      (fun t => tendsto_const_nhds.congr' ((memI_ev t).mono fun A hA =>
        (indicator_of_notMem (fun h : t ∈ (Icc (-A) A)ᶜ => h hA) _).symm))
    simp only [lintegral_zero] at this
    refine this.congr fun A => ?_
    rw [lintegral_indicator measurableSet_Icc.compl]
  have haa : Tendsto (fun A => aa g A) atTop (𝓝 S) := by
    have := dct0 (fun A t => (Icc (-A) A).indicator (fun t => g t ^ 2) t) (fun t => g t ^ 2) (fun t => g t ^ 2)
      (fun A => hg2.indicator measurableSet_Icc)
      (fun A t => indicator_le_self _ _ t) hS
      (fun t => tendsto_const_nhds.congr' ((memI_ev t).mono fun A hA =>
        (indicator_of_mem hA _).symm))
    refine this.congr fun A => ?_
    rw [lintegral_indicator measurableSet_Icc]; rfl
  -- the pointwise-in-A bound
  have hbound : ∀ c : ℝ≥0∞, c ≠ 0 → c ≠ ⊤ → ∀ A, A0 < A →
      aa g A ≤ C * (64 * ∫⁻ t, g t ^ 2 * ENNReal.ofReal (om A t)) +
        C * (c * (128 * ∫⁻ t in (Icc (-A) A)ᶜ, g t ^ 2) + c⁻¹ * (16 * S)) + E := by
    intro c hc0 hct A hA
    refine (H A hA).trans ?_
    have hT1 : T1 g A ≤ 64 * ∫⁻ t, g t ^ 2 * ENNReal.ofReal (om A t) :=
      (B1 g hg A).trans (mlm (setLIntegral_le_lintegral _ _) 64)
    have mJ : Measurable (Function.uncurry fun s t : ℝ => Ke (s - t) * g t) :=
      (Ke_meas.comp (measurable_fst.sub measurable_snd)).mul (hg.comp measurable_snd)
    set r := fun s => ∫⁻ t in (Icc (-A) A)ᶜ, Ke (s - t) * g t
    set G := fun s => ∫⁻ t, Ke (s - t) * g t
    have mr : Measurable r := mJ.lintegral_prod_right
    have mG : Measurable G := mJ.lintegral_prod_right
    have hr2 : ∫⁻ s in Icc (-A) A, r s ^ 2 ≤ 128 * ∫⁻ t in (Icc (-A) A)ᶜ, g t ^ 2 := by
      have := QL2 (Icc (-A) A) (Icc (-A) A)ᶜ measurableSet_Icc g _ hg (W_meas A) 4 16
        (fun s hs => by rw [← ofReal4]; exact L1a A s hs) (h2om A)
      refine this.trans ?_
      calc 4 * 16 * ∫⁻ t in (Icc (-A) A)ᶜ, g t ^ 2 * ENNReal.ofReal (om A t)
          ≤ 4 * 16 * ∫⁻ t in (Icc (-A) A)ᶜ, g t ^ 2 * 2 := by
            gcongr with t
            calc ENNReal.ofReal (om A t) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (om_le_two A t)
              _ = 2 := by norm_num
        _ = _ := by rw [lintegral_mul_const _ hg2]; ring
    have hG2 : ∫⁻ s in Icc (-A) A, G s ^ 2 ≤ 16 * S := by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      have := Yg univ g hg
      simp only [Measure.restrict_univ] at this
      exact this
    have hT2 : T2 g A ≤ c * (128 * ∫⁻ t in (Icc (-A) A)ᶜ, g t ^ 2) + c⁻¹ * (16 * S) := by
      calc T2 g A ≤ ∫⁻ s in Icc (-A) A, (c * r s ^ 2 + c⁻¹ * G s ^ 2) :=
            lintegral_mono fun s => amgm _ _ c hc0 hct
        _ = c * (∫⁻ s in Icc (-A) A, r s ^ 2) + c⁻¹ * ∫⁻ s in Icc (-A) A, G s ^ 2 := by
            rw [lintegral_add_left ((mr.pow_const 2).const_mul _), lintegral_const_mul _ (mr.pow_const 2),
              lintegral_const_mul _ (mG.pow_const 2)]
        _ ≤ _ := by gcongr
    gcongr
  -- pass to the limit in `A`, then in `c`
  have hc : ∀ n : ℕ, 0 < n → S ≤ C * ((n : ℝ≥0∞)⁻¹ * (16 * S)) + E := by
    intro n hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    have hR : Tendsto (fun A => C * (64 * ∫⁻ t, g t ^ 2 * ENNReal.ofReal (om A t)) +
        C * ((n : ℝ≥0∞) * (128 * ∫⁻ t in (Icc (-A) A)ᶜ, g t ^ 2) + (n : ℝ≥0∞)⁻¹ * (16 * S)) + E)
        atTop (𝓝 (C * (64 * 0) + C * ((n : ℝ≥0∞) * (128 * 0) + (n : ℝ≥0∞)⁻¹ * (16 * S)) + E)) := by
      refine ((ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hY (Or.inr (by norm_num))) (Or.inr hC)).add
        (ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hZ
          (Or.inr (by norm_num))) (Or.inr (ENNReal.natCast_ne_top n))).add tendsto_const_nhds)
          (Or.inr hC))).add tendsto_const_nhds
    have := le_of_tendsto_of_tendsto haa hR
      ((eventually_gt_atTop A0).mono (hbound n hn0 (ENNReal.natCast_ne_top n)))
    simpa using this
  have hlim : Tendsto (fun n : ℕ => C * ((n : ℝ≥0∞)⁻¹ * (16 * S)) + E) atTop (𝓝 (C * (0 * (16 * S)) + E)) :=
    (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr (ENNReal.mul_ne_top (by norm_num) hS))) (Or.inr hC)).add tendsto_const_nhds
  have := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hc)
  simpa using this

end RLG

end

section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG

lemma oil {α : Type*} [MeasurableSpace α] (μ : Measure α) (φ : α → ℝ) (h : ∀ a, 0 ≤ φ a) :
    ENNReal.ofReal (∫ a, φ a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal (φ a) ∂μ := by
  by_cases hi : Integrable φ μ
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h)]
  · rw [integral_undef hi, ENNReal.ofReal_zero]; exact bot_le

lemma kp_int (s : ℝ) : Integrable (fun t => kp (s - t)) := by
  refine ⟨(kp_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => kp_nonneg _)]
  have : ∫⁻ t, ENNReal.ofReal (kp (s - t)) = ∫⁻ t, Ke (s - t) := rfl
  rw [this, lintegral_sub_left_eq_self (fun u => Ke u) s]
  exact lt_of_le_of_lt Ke_tot ENNReal.ofReal_lt_top

/-- Real-valued core of the `G∞` version of Lemma 3.2. -/
theorem core_real (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (M : ℝ) (hfM : ∀ t, f t ≤ M)
    (C ε A0 : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hineq : ∀ A : ℝ, A0 < A →
      ∫ t in Icc (-A) A, f t ^ 2 ≤
        C * (∫ s in (Icc (-A) A)ᶜ, (∫ t in Icc (-A) A, kp (s - t) * f t) ^ 2) +
        C * (∫ s in Icc (-A) A,
            ((∫ t, kp (s - t) * f t) - ∫ t in Icc (-A) A, kp (s - t) * f t) * ∫ t, kp (s - t) * f t) + ε) :
    Integrable (fun t => f t ^ 2) ∧ ∫ t, f t ^ 2 ≤ ε := by
  have hM : 0 ≤ M := (hf0 0).trans (hfM 0)
  set g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (f t)
  have hg : Measurable g := ENNReal.measurable_ofReal.comp hf
  have hgM : ∀ t, g t ≤ ENNReal.ofReal M := fun t => ENNReal.ofReal_le_ofReal (hfM t)
  have hsq : ∀ t, ENNReal.ofReal (f t ^ 2) = g t ^ 2 := fun t => ENNReal.ofReal_pow (hf0 t) 2
  have hkf : ∀ s t, ENNReal.ofReal (kp (s - t) * f t) = Ke (s - t) * g t := fun s t =>
    ENNReal.ofReal_mul (kp_nonneg _)
  have hint : ∀ s, Integrable (fun t => kp (s - t) * f t) := fun s =>
    (kp_int s).mul_bdd hf.aestronglyMeasurable (c := M) (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 t)]; exact hfM t)
  have kfn : ∀ s t, 0 ≤ kp (s - t) * f t := fun s t => mul_nonneg (kp_nonneg _) (hf0 t)
  have H : ∀ A, A0 < A → aa g A ≤ ENNReal.ofReal C * T1 g A + ENNReal.ofReal C * T2 g A + ENNReal.ofReal ε := by
    intro A hA
    set I := Icc (-A) A
    have hdiff : ∀ s, (∫ t, kp (s - t) * f t) - ∫ t in I, kp (s - t) * f t = ∫ t in Iᶜ, kp (s - t) * f t :=
      fun s => by rw [← integral_add_compl measurableSet_Icc (hint s)]; ring
    have X1n : 0 ≤ ∫ s in Iᶜ, (∫ t in I, kp (s - t) * f t) ^ 2 := integral_nonneg fun s => sq_nonneg _
    have X2n : 0 ≤ ∫ s in I, ((∫ t, kp (s - t) * f t) - ∫ t in I, kp (s - t) * f t) * ∫ t, kp (s - t) * f t :=
      integral_nonneg fun s => by
        rw [hdiff]; exact mul_nonneg (integral_nonneg fun t => kfn s t) (integral_nonneg fun t => kfn s t)
    have hX1 : ENNReal.ofReal (∫ s in Iᶜ, (∫ t in I, kp (s - t) * f t) ^ 2) ≤ T1 g A := by
      refine (oil _ _ fun s => sq_nonneg _).trans (lintegral_mono fun s => ?_)
      rw [ENNReal.ofReal_pow (integral_nonneg fun t => kfn s t)]
      gcongr
      refine (oil _ _ fun t => kfn s t).trans (le_of_eq ?_)
      simp only [hkf, I]
    have hX2 : ENNReal.ofReal (∫ s in I, ((∫ t, kp (s - t) * f t) - ∫ t in I, kp (s - t) * f t) *
        ∫ t, kp (s - t) * f t) ≤ T2 g A := by
      refine (oil _ _ fun s => ?_).trans (lintegral_mono fun s => ?_)
      · rw [hdiff]; exact mul_nonneg (integral_nonneg fun t => kfn s t) (integral_nonneg fun t => kfn s t)
      · rw [hdiff, ENNReal.ofReal_mul (integral_nonneg fun t => kfn s t)]
        gcongr
        · refine (oil _ _ fun t => kfn s t).trans (le_of_eq ?_); simp only [hkf, I]
        · refine (oil _ _ fun t => kfn s t).trans (le_of_eq ?_); simp only [hkf, I]
    have hII : IntegrableOn (fun t => f t ^ 2) I := by
      refine Integrable.mono' (integrable_const (M ^ 2)) (hf.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hf0 t) (hfM t) 2
    calc aa g A = ENNReal.ofReal (∫ t in I, f t ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal hII (ae_of_all _ fun t => sq_nonneg _)]
          simp only [aa, hsq, I]
      _ ≤ ENNReal.ofReal (C * (∫ s in Iᶜ, (∫ t in I, kp (s - t) * f t) ^ 2) +
          C * (∫ s in I, ((∫ t, kp (s - t) * f t) - ∫ t in I, kp (s - t) * f t) *
            ∫ t, kp (s - t) * f t) + ε) := ENNReal.ofReal_le_ofReal (hineq A hA)
      _ = ENNReal.ofReal C * ENNReal.ofReal (∫ s in Iᶜ, (∫ t in I, kp (s - t) * f t) ^ 2) +
          ENNReal.ofReal C * ENNReal.ofReal (∫ s in I, ((∫ t, kp (s - t) * f t) -
            ∫ t in I, kp (s - t) * f t) * ∫ t, kp (s - t) * f t) + ENNReal.ofReal ε := by
          rw [ENNReal.ofReal_add (by positivity) hε, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul hC, ENNReal.ofReal_mul hC]
      _ ≤ _ := by gcongr
  have hfin := phase1 g hg M hM hgM _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top A0 H
  have hle := phase2 g hg M hgM _ _ ENNReal.ofReal_ne_top A0 H hfin
  have hl : ∫⁻ t, ENNReal.ofReal (f t ^ 2) = ∫⁻ t, g t ^ 2 := by simp only [hsq]
  refine ⟨⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => sq_nonneg _), hl]
    exact lt_top_iff_ne_top.2 hfin
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => sq_nonneg _)
      (hf.pow_const 2).aestronglyMeasurable, hl]
    exact ENNReal.toReal_le_of_le_ofReal hε hle

/-- `G∞` version of Lemma 3.2 (same shape as `lemma32_l2`, with the last factor over all of `ℝ`). -/
theorem lemma32_ginf (F : ℝ → ℂ) (hFm : AEStronglyMeasurable F volume) (M : ℝ)
    (hFM : ∀ t, ‖F t‖ ≤ M) (C ε A0 : ℝ) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hineq : ∀ A : ℝ, A0 < A →
      ∫ t in Set.Icc (-A) A, ‖F t‖ ^ 2 ≤
        C * (∫ s in (Set.Icc (-A) A)ᶜ,
            (∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖) ^ 2) +
        C * (∫ s in Set.Icc (-A) A,
            ((∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖) -
              ∫ t in Set.Icc (-A) A, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖) *
            ∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖) + ε) :
    Integrable (fun t => ‖F t‖ ^ 2) volume ∧ ∫ t, ‖F t‖ ^ 2 ≤ ε := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hFM 0)
  set f : ℝ → ℝ := fun t => min ‖hFm.mk F t‖ M
  have hf : Measurable f := hFm.stronglyMeasurable_mk.measurable.norm.min measurable_const
  have hae : ∀ᵐ t, ‖F t‖ = f t := hFm.ae_eq_mk.mono fun t ht => by
    simp only [f, ← ht]; exact (min_eq_left (hFM t)).symm
  have e1 : ∀ (S : Set ℝ) (s : ℝ), ∫ t in S, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖ =
      ∫ t in S, kp (s - t) * f t := fun S s =>
    integral_congr_ae (ae_restrict_of_ae (hae.mono fun t ht => by simp only []; rw [ht]; rfl))
  have e2 : ∀ s : ℝ, ∫ t, (1 + |s - t|) ^ (-(3 / 2 : ℝ)) * ‖F t‖ = ∫ t, kp (s - t) * f t := fun s =>
    integral_congr_ae (hae.mono fun t ht => by simp only []; rw [ht]; rfl)
  have e3 : ∀ S : Set ℝ, ∫ t in S, ‖F t‖ ^ 2 = ∫ t in S, f t ^ 2 := fun S =>
    integral_congr_ae (ae_restrict_of_ae (hae.mono fun t ht => by simp only []; rw [ht]))
  have hae2 : (fun t => ‖F t‖ ^ 2) =ᵐ[volume] fun t => f t ^ 2 := hae.mono fun t ht => by simp only []; rw [ht]
  simp only [e1, e2, e3] at hineq
  obtain ⟨h1, h2⟩ := core_real f hf (fun t => le_min (norm_nonneg _) hM) M (fun t => min_le_right _ _)
    C ε A0 hC hε hineq
  exact ⟨h1.congr hae2.symm, by rw [integral_congr_ae hae2]; exact h2⟩

end RLG

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

namespace RLN




lemma cont_pt2 : Continuous (fun q : ℝ × ℝ => (pt q.1 q.2 : R2)) := by
  have : (fun q : ℝ × ℝ => (pt q.1 q.2 : R2)) = fun q => q.1 • pt 1 0 + q.2 • pt 0 1 := by
    funext q; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop







end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

attribute [local instance] instNACG_CLM2n

namespace RLN

attribute [local instance] instBS2n


lemma rf_eq (c0 : ℝ) (y : R2) : rf c0 y = pt (y 0) (2 * c0 - y 1) := by
  ext i; fin_cases i <;> simp [rf, pt]


lemma sub_pt (x : R2) (a b : ℝ) : x - pt a b = pt (x 0 - a) (x 1 - b) := by
  ext i; fin_cases i <;> simp [pt]










lemma gpt_cont (f : ℝ → ℝ) (hf : Continuous f) : Continuous (gpt f) :=
  cont_pt2.comp (continuous_id.prodMk hf)

lemma rf_gpt (c0 : ℝ) (f : ℝ → ℝ) (s : ℝ) : rf c0 (gpt f s) = pt s (2 * c0 - f s) := by
  rw [rf_eq]; simp [gpt, pt]






section VF
variable (k : ℝ) (hk : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) (lo hi c0 a b : ℝ)
  (hlo : ∀ s, lo ≤ f s) (hhi : ∀ s, f s ≤ hi) (hc0 : c0 < lo) (ha : hi < a)
  (c : ℝ → ℂ) (hc : AEStronglyMeasurable c volume) (Mc : ℝ) (hMc : ∀ s, ‖c s‖ ≤ Mc)


lemma P0_phi (y x : R2) : P0 k (x - y) = Phi k x y := by
  rw [RLM.phi_shift k x y]; rfl



end VF

end RLN

end




section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN

lemma norm_pt_neg (a b : ℝ) : ‖(pt (-a) b : R2)‖ = ‖(pt a b : R2)‖ := by
  simp [EuclideanSpace.norm_eq, pt, Fin.sum_univ_two]

lemma phi_symm (k : ℝ) (a b : R2) : Phi k a b = Phi k b a := by
  unfold Phi; rw [norm_sub_rev]

lemma phi_refl (k c0 : ℝ) (f : ℝ → ℝ) (x : R2) (s : ℝ) :
    Phi k (gpt f s) (pt (x 0) (2 * c0 - x 1)) = Phi k x (rf c0 (gpt f s)) := by
  unfold Phi
  have : ‖gpt f s - pt (x 0) (2 * c0 - x 1)‖ = ‖x - rf c0 (gpt f s)‖ := by
    rw [rf_gpt, sub_pt, sub_pt, ← norm_pt_neg]; congr 1; ext i; fin_cases i <;> simp [pt, gpt] <;> ring
  rw [this]

/-- the boundary data of the Dirichlet problem -/
lemma rep_V (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (w : R2 → ℂ) (h : ℝ)
    (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f))
    (hb : IsBC1On (stripPlus f h) w Dw) (hH : IsHelmholtzOn (Dplus f) k w)
    (hw : ∀ s, w (gpt f s) = 0)
    (hu : ℝ) (ψ : ℝ → ℂ) (hψ : MemLp ψ ⊤ volume)
    (hrep : ∀ x ∈ Uplus hu, w x = 2 * ∫ t, dPhi_dy2 k x (pt t hu) * ψ t)
    (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (huH : hu + 2 ≤ H)
    (hband : ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb)
    (lo c0 : ℝ) (hlo : ∀ s, lo ≤ f s) (hc0 : c0 < lo) (x : R2) (hx : H < x 1) :
    w x = -V k c0 f (fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) x := by
  have hlx : lo < x 1 := by
    have := hlo 0; have := RLM.f_le_fsup f hf 0; linarith
  rw [RLM.w_bdry_rep f hf k hk w h hh Dw hc hb hH hw hu ψ hψ hrep H hHf hhH huH hband x
    (pt (x 0) (2 * c0 - x 1)) hx (lo - c0) (by linarith) (fun s => by
      simp [pt]; linarith [hlo s]) (by simp [pt])]
  unfold V; congr 1; congr 1; ext s
  simp only [PJ]
  rw [P0_phi, P0_phi, phi_refl, phi_symm k (gpt f s) x]





end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN

lemma pt0' (a b : ℝ) : (pt a b : R2) 0 = a := by simp [pt]
lemma pt1' (a b : ℝ) : (pt a b : R2) 1 = b := by simp [pt]

lemma conn_above (F : ℝ → ℝ) (hF : Continuous F) :
    IsConnected {x : R2 | F (x 0) < x 1} := by
  have himg : {x : R2 | F (x 0) < x 1} =
      (fun q : ℝ × ℝ => pt q.1 (F q.1 + q.2)) '' (Set.univ ×ˢ Set.Ioi 0) := by
    ext x
    constructor
    · intro hx
      refine ⟨(x 0, x 1 - F (x 0)), ⟨trivial, ?_⟩, ?_⟩
      · simp only [Set.mem_Ioi, sub_pos]; exact hx
      · ext i; fin_cases i <;> simp [pt]
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      simp only [Set.mem_setOf_eq, pt0', pt1']
      simp only [Set.mem_Ioi] at hq
      linarith
  rw [himg]
  refine (isConnected_univ.prod isConnected_Ioi).image _ (Continuous.continuousOn ?_)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop



/-- the side terms on `x₁ = a` are small where `w`, `∇w` are small -/
lemma side_small (f : ℝ → ℝ) (hfc : Continuous f) (w : R2 → ℂ) (hc : ContDiffOn ℝ 2 w (Dplus f))
    (a L lo ε : ℝ) (hlo : lo ≤ f a) (hL : f a < L) (hε : 0 ≤ ε)
    (hs : ∀ y : R2, y ∈ Dplus f → y 1 ≤ L → y 0 = a → ‖w y‖ ≤ ε ∧ ‖fderiv ℝ w y‖ ≤ ε) :
    ‖∫ y in f a..L, RLM.RP (fun y => conj (w y)) w (pt a y)‖ ≤ 2 * ε ^ 2 * (L - lo) ∧
    ‖∫ y in f a..L, RLM.GF (fun y => conj (w y)) w (pt 1 0) (pt a y)‖ ≤ 2 * ε ^ 2 * (L - lo) := by
  have hDo : IsOpen (Dplus f) :=
    isOpen_lt (hfc.comp (by fun_prop : Continuous fun y : R2 => y 0)) (by fun_prop)
  have len : |L - f a| ≤ L - lo := by rw [abs_of_pos (by linarith)]; linarith
  have e10 : ‖(pt 1 0 : R2)‖ ≤ 1 := RLM.unit_e 1 0 (by norm_num)
  have e01 : ‖(pt 0 1 : R2)‖ ≤ 1 := RLM.unit_e 0 1 (by norm_num)
  have pw : ∀ y ∈ Set.uIoc (f a) L, (‖RLM.RP (fun y => conj (w y)) w (pt a y)‖ ≤ 2 * ε ^ 2 ∧
      ‖RLM.GF (fun y => conj (w y)) w (pt 1 0) (pt a y)‖ ≤ 2 * ε ^ 2) := by
    intro y hy
    rw [Set.uIoc_of_le hL.le] at hy
    have hD : pt a y ∈ Dplus f := by
      show f ((pt a y : R2) 0) < (pt a y : R2) 1; simp [pt]; exact hy.1
    obtain ⟨b1, b2⟩ := hs (pt a y) hD (by simp [pt]; exact hy.2) (by simp [pt])
    have dw : DifferentiableAt ℝ w (pt a y) :=
      (hc.differentiableOn (by norm_num) _ hD).differentiableAt (hDo.mem_nhds hD)
    have de : ∀ e : R2, ‖e‖ ≤ 1 → ‖fderiv ℝ w (pt a y) e‖ ≤ ε := fun e he =>
      ((fderiv ℝ w (pt a y)).le_opNorm e).trans (by nlinarith [norm_nonneg (fderiv ℝ w (pt a y))])
    unfold RLM.RP RLM.GF
    rw [RLM.fderiv_conj dw, RLM.fderiv_conj dw]
    constructor
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      have := de _ e01; have := de _ e10
      nlinarith [norm_nonneg (fderiv ℝ w (pt a y) (pt 0 1)), norm_nonneg (fderiv ℝ w (pt a y) (pt 1 0))]
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      have := de _ e10
      nlinarith [norm_nonneg (fderiv ℝ w (pt a y) (pt 1 0)), norm_nonneg (w (pt a y))]
  have e2 : 0 ≤ 2 * ε ^ 2 := by positivity
  exact ⟨(intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => (pw y hy).1).trans
      (mul_le_mul_of_nonneg_left len e2),
    (intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => (pw y hy).2).trans
      (mul_le_mul_of_nonneg_left len e2)⟩


end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN






lemma Dplus_open (f : ℝ → ℝ) (hfc : Continuous f) : IsOpen (Dplus f) :=
  isOpen_lt (hfc.comp (by fun_prop : Continuous fun y : R2 => y 0)) (by fun_prop)





/-- **Representation everywhere in `D⁺`**: `w = -V φ` on all of `D⁺`, by unique continuation from
the region above `Γ_H`. -/
theorem rep_all (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k) (w : R2 → ℂ) (h : ℝ)
    (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ)) (hc : ContDiffOn ℝ 2 w (Dplus f))
    (hb : IsBC1On (stripPlus f h) w Dw) (hH : IsHelmholtzOn (Dplus f) k w)
    (hw : ∀ s, w (gpt f s) = 0)
    (hu : ℝ) (ψ : ℝ → ℂ) (hψ : MemLp ψ ⊤ volume)
    (hrep : ∀ x ∈ Uplus hu, w x = 2 * ∫ t, dPhi_dy2 k x (pt t hu) * ψ t)
    (H : ℝ) (hHf : fsup f < H) (hhH : h ≤ H) (huH : hu + 2 ≤ H)
    (hband : ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb)
    (lo c0 : ℝ) (hlo : ∀ s, lo ≤ f s) (hc0 : c0 < lo) :
    ∀ x ∈ Dplus f,
      w x = -V k c0 f (fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) x := by
  have hfc : Continuous f := hf.1.continuous
  obtain ⟨B, hB⟩ := hf.2.2.2.1
  obtain ⟨Cb, hCb⟩ := hb.2
  have hfs : ∀ s, f s ≤ fsup f := RLM.f_le_fsup f hf
  set φ : ℝ → ℂ := fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)
  have cD : Continuous fun s => Dw (gpt f s) (pt 0 1) :=
    (hb.1.2.1.comp_continuous (gpt_cont f hfc) (fun s => RLM.gpt_strip f hf h hh s)).clm_apply
      continuous_const
  have φc : Continuous φ :=
    (Complex.continuous_ofReal.comp (continuous_const.add (hf.2.1.pow 2))).mul cD
  have φb : ∀ s, ‖φ s‖ ≤ (1 + B ^ 2) * Cb := fun s => by
    simp only [φ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    have d1 : 1 + deriv f s ^ 2 ≤ 1 + B ^ 2 := by
      have := hB s; nlinarith [abs_nonneg (deriv f s), sq_abs (deriv f s)]
    have Cb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb _ (RLM.gpt_strip f hf h hh 0)).1
    refine mul_le_mul d1 (((Dw (gpt f s)).le_opNorm _).trans ?_) (norm_nonneg _) (by positivity)
    have := (hCb _ (RLM.gpt_strip f hf h hh s)).2
    have e01 : ‖(pt 0 1 : R2)‖ ≤ 1 := RLM.unit_e 0 1 (by norm_num)
    nlinarith [norm_nonneg (Dw (gpt f s)), norm_nonneg (pt 0 1 : R2)]
  have hV := V_cd2 k hk f hf.1 B hB lo (fsup f) c0 hlo hfs hc0 φ φc.aestronglyMeasurable _ φb
  have hVH := V_helm2 k hk f hf.1 B hB lo (fsup f) c0 hlo hfs hc0 φ φc.aestronglyMeasurable _ φb
  have hnH : IsHelmholtzOn (Dplus f) k (fun x => -V k c0 f φ x) := fun x hx => by
    have e := hVH x hx
    rw [show (fun x => -V k c0 f φ x) = -(V k c0 f φ) from rfl, InnerProductSpace.laplacian_neg]
    simp only [Pi.neg_apply]; linear_combination -e
  intro x hx
  exact helmholtz_unique_continuation k (Dplus f) (Dplus_open f hfc) (conn_above f hfc) w
    (fun x => -V k c0 f φ x) hc hV.neg hH hnH {x : R2 | H < x 1}
    (isOpen_lt continuous_const (by fun_prop)) ⟨pt 0 (H + 1), by simp [pt]⟩
    (fun y hy => by
      show f (y 0) < y 1
      have : H < y 1 := hy
      linarith [hfs (y 0)])
    (fun y hy => rep_V f hf k hk w h hh Dw hc hb hH hw hu ψ hψ hrep H hHf hhH huH hband lo c0 hlo hc0 y hy)
    x hx

end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN



lemma kp_tend (s : ℝ) (l : Filter ℝ) (hl : Tendsto (fun t => |t - s|) l atTop) :
    Tendsto (fun t => RLG.kp (t - s)) l (𝓝 0) := by
  unfold RLG.kp
  exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/2)).comp
    (tendsto_atTop_add_const_left _ 1 hl)

lemma G_tend (g : ℝ → ℝ) (hg : AEStronglyMeasurable g volume) (hg2 : Integrable fun s => g s ^ 2)
    (l : Filter ℝ) [l.IsCountablyGenerated] (hl : ∀ s, Tendsto (fun t => |t - s|) l atTop) :
    Tendsto (fun t => ∫ s, RLG.kp (t - s) * g s ^ 2) l (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := l)
    (F := fun t s => RLG.kp (t - s) * g s ^ 2) (f := fun _ => 0) (fun s => g s ^ 2)
    (Eventually.of_forall fun t =>
      ((RLG.kp_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul (hg.pow 2)))
    (Eventually.of_forall fun t => ae_of_all _ fun s => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (RLG.kp_nonneg _) (sq_nonneg _))]
      have : RLG.kp (t - s) ≤ 1 := RLM.w_le _
      nlinarith [sq_nonneg (g s), RLG.kp_nonneg (t - s)])
    hg2 (ae_of_all _ fun s => by
      have := (kp_tend s l (hl s)).mul_const (g s ^ 2); simpa using this)
  simpa using this

set_option maxHeartbeats 1000000 in
/-- the kernel average of an `L² ∩ L^∞` density tends to zero at infinity -/
lemma conv_decay (g : ℝ → ℝ) (hg : AEStronglyMeasurable g volume) (hg0 : ∀ s, 0 ≤ g s)
    (hg2 : Integrable fun s => g s ^ 2) (M : ℝ) (hM : ∀ s, g s ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ |t| → ∫ s, RLG.kp (t - s) * g s ≤ ε := by
  intro ε hε
  set I0 := ∫ u, RLG.kp u
  have I0n : 0 ≤ I0 := integral_nonneg RLG.kp_nonneg
  set η := ε / (2 * (I0 + 1))
  have hη : 0 < η := by positivity
  have hl1 : ∀ s : ℝ, Tendsto (fun t => |t - s|) atTop atTop := fun s =>
    tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ (-s) tendsto_id)
  have hl2 : ∀ s : ℝ, Tendsto (fun t => |t - s|) atBot atTop := fun s =>
    tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right _ (-s) tendsto_id)
  have tgt : 0 < 2 * η * ε := by positivity
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 ((G_tend g hg hg2 atTop hl1).eventually (gt_mem_nhds tgt))
  obtain ⟨T2, hT2⟩ := eventually_atBot.1 ((G_tend g hg hg2 atBot hl2).eventually (gt_mem_nhds tgt))
  refine ⟨max T1 (-T2), fun t ht => ?_⟩
  have hG : ∫ s, RLG.kp (t - s) * g s ^ 2 < 2 * η * ε := by
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at ht; exact hT1 t ((le_max_left _ _).trans ht)
    · rw [abs_of_neg h0] at ht; exact hT2 t (by linarith [le_max_right T1 (-T2)])
  have hkp : Integrable fun s => RLG.kp (t - s) := RLG.kp_int t
  have hint2 : Integrable fun s => RLG.kp (t - s) * g s ^ 2 :=
    hg2.bdd_mul (c := 1) ((RLG.kp_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (RLG.kp_nonneg _)]; exact RLM.w_le _)
  have hI : ∫ s, RLG.kp (t - s) = I0 := integral_sub_left_eq_self (fun u => RLG.kp u) volume t
  have pw : ∀ s, RLG.kp (t - s) * g s ≤ η * RLG.kp (t - s) + (1 / (4 * η)) * (RLG.kp (t - s) * g s ^ 2) :=
    fun s => by
    have hk := RLG.kp_nonneg (t - s)
    have am : g s ≤ η + g s ^ 2 / (4 * η) := by
      rw [← sub_nonneg]
      have : η + g s ^ 2 / (4 * η) - g s = (g s - 2 * η) ^ 2 / (4 * η) := by field_simp; ring
      rw [this]; positivity
    calc RLG.kp (t - s) * g s ≤ RLG.kp (t - s) * (η + g s ^ 2 / (4 * η)) :=
          mul_le_mul_of_nonneg_left am hk
      _ = _ := by field_simp
  have := integral_mono_of_nonneg (g := fun s => η * RLG.kp (t - s) + 1 / (4 * η) * (RLG.kp (t - s) * g s ^ 2)) (Eventually.of_forall fun s => mul_nonneg (RLG.kp_nonneg _) (hg0 s))
    (by exact (hkp.const_mul η).add (hint2.const_mul _)) (Eventually.of_forall pw)
  rw [integral_add (hkp.const_mul η) (hint2.const_mul _), integral_const_mul, integral_const_mul, hI] at this
  have e1 : η * I0 ≤ ε / 2 := by
    simp only [η]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have e2 : 1 / (4 * η) * ∫ s, RLG.kp (t - s) * g s ^ 2 ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

lemma rp_pt (f : ℝ → ℝ) (hfc : Continuous f) (w : R2 → ℂ) (hc : ContDiffOn ℝ 2 w (Dplus f))
    (y : R2) (hD : y ∈ Dplus f) (m : ℝ) (b1 : ‖w y‖ ≤ m) (b2 : ‖fderiv ℝ w y‖ ≤ m) :
    ‖RLM.RP (fun y => conj (w y)) w y‖ ≤ 2 * m ^ 2 ∧
    ‖RLM.GF (fun y => conj (w y)) w (pt 1 0) y‖ ≤ 2 * m ^ 2 := by
  have e10 : ‖(pt 1 0 : R2)‖ ≤ 1 := RLM.unit_e 1 0 (by norm_num)
  have e01 : ‖(pt 0 1 : R2)‖ ≤ 1 := RLM.unit_e 0 1 (by norm_num)
  have dw : DifferentiableAt ℝ w y :=
    (hc.differentiableOn (by norm_num) _ hD).differentiableAt ((Dplus_open f hfc).mem_nhds hD)
  have de : ∀ e : R2, ‖e‖ ≤ 1 → ‖fderiv ℝ w y e‖ ≤ m := fun e he =>
    ((fderiv ℝ w y).le_opNorm e).trans (by nlinarith [norm_nonneg (fderiv ℝ w y)])
  unfold RLM.RP RLM.GF
  rw [RLM.fderiv_conj dw, RLM.fderiv_conj dw]
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have := de _ e01; have := de _ e10
    nlinarith [norm_nonneg (fderiv ℝ w y (pt 0 1)), norm_nonneg (fderiv ℝ w y (pt 1 0))]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    have := de _ e10
    nlinarith [norm_nonneg (fderiv ℝ w y (pt 1 0)), norm_nonneg (w y)]

lemma ind_int_le (a L c δ : ℝ) (haL : a ≤ L) (hδ : 0 ≤ δ) (hc : c = a + δ) :
    ∫ y in a..L, (Iic c).indicator (fun _ => (1:ℝ)) y ≤ δ := by
  rw [intervalIntegral.integral_of_le haL, integral_indicator measurableSet_Iic, setIntegral_const,
    smul_eq_mul, mul_one, measureReal_restrict_apply measurableSet_Iic]
  calc volume.real (Iic c ∩ Ioc a L)
      ≤ volume.real (Ioc a c) := by
        refine measureReal_mono (fun y hy => ⟨hy.2.1, hy.1⟩) (by simp)
    _ = δ := by rw [Real.volume_real_Ioc]; subst hc; simp [hδ]

/-- refined side bound: a layer of thickness `δ` above `Γ` where only boundedness is known -/
lemma side_small2 (f : ℝ → ℝ) (hfc : Continuous f) (w : R2 → ℂ) (hc : ContDiffOn ℝ 2 w (Dplus f))
    (a L lo ε C δ : ℝ) (hlo : lo ≤ f a) (hL : f a < L) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hC : ∀ y : R2, y ∈ Dplus f → y 1 ≤ L → y 0 = a → ‖w y‖ ≤ C ∧ ‖fderiv ℝ w y‖ ≤ C)
    (hs : ∀ y : R2, y ∈ Dplus f → y 1 ≤ L → y 0 = a → f a + δ ≤ y 1 →
      ‖w y‖ ≤ ε ∧ ‖fderiv ℝ w y‖ ≤ ε) :
    ‖∫ y in f a..L, RLM.RP (fun y => conj (w y)) w (pt a y)‖ ≤ 2 * ε ^ 2 * (L - lo) + 2 * C ^ 2 * δ ∧
    ‖∫ y in f a..L, RLM.GF (fun y => conj (w y)) w (pt 1 0) (pt a y)‖ ≤
      2 * ε ^ 2 * (L - lo) + 2 * C ^ 2 * δ := by
  set bnd : ℝ → ℝ := fun y => 2 * ε ^ 2 + 2 * C ^ 2 * (Iic (f a + δ)).indicator (fun _ => (1:ℝ)) y
  have hanti : Antitone ((Iic (f a + δ)).indicator (fun _ => (1:ℝ))) := fun x y hxy => by
    by_cases hy : y ∈ Iic (f a + δ)
    · rw [indicator_of_mem hy, indicator_of_mem (show x ∈ Iic (f a + δ) from le_trans hxy hy)]
    · rw [indicator_of_notMem hy]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hii : IntervalIntegrable ((Iic (f a + δ)).indicator (fun _ => (1:ℝ))) volume (f a) L :=
    hanti.intervalIntegrable
  have hbi : IntervalIntegrable bnd volume (f a) L :=
    intervalIntegrable_const.add (hii.const_mul _)
  have hint : ∫ y in f a..L, bnd y ≤ 2 * ε ^ 2 * (L - lo) + 2 * C ^ 2 * δ := by
    simp only [bnd]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hii.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    have i1 := ind_int_le (f a) L (f a + δ) δ hL.le hδ rfl
    have : (L - f a) * (2 * ε ^ 2) ≤ 2 * ε ^ 2 * (L - lo) := by nlinarith [sq_nonneg ε]
    nlinarith [sq_nonneg C]
  have pw : ∀ y ∈ Ioc (f a) L, ‖RLM.RP (fun y => conj (w y)) w (pt a y)‖ ≤ bnd y ∧
      ‖RLM.GF (fun y => conj (w y)) w (pt 1 0) (pt a y)‖ ≤ bnd y := by
    intro y hy
    have hD : pt a y ∈ Dplus f := by
      show f ((pt a y : R2) 0) < (pt a y : R2) 1; simp [pt]; exact hy.1
    have hyL : (pt a y : R2) 1 ≤ L := by simp [pt]; exact hy.2
    have h0 : (pt a y : R2) 0 = a := by simp [pt]
    have i0 : 0 ≤ (Iic (f a + δ)).indicator (fun _ => (1:ℝ)) y :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hy2 : f a + δ ≤ y
    · obtain ⟨b1, b2⟩ := hs _ hD hyL h0 (by simp [pt]; exact hy2)
      obtain ⟨r1, r2⟩ := rp_pt f hfc w hc _ hD ε b1 b2
      have : 2 * ε ^ 2 ≤ bnd y := by simp only [bnd]; nlinarith [sq_nonneg C]
      exact ⟨r1.trans this, r2.trans this⟩
    · push Not at hy2
      obtain ⟨b1, b2⟩ := hC _ hD hyL h0
      obtain ⟨r1, r2⟩ := rp_pt f hfc w hc _ hD C b1 b2
      have : 2 * C ^ 2 ≤ bnd y := by
        simp only [bnd]; rw [indicator_of_mem (show y ∈ Iic (f a + δ) from hy2.le)]
        nlinarith [sq_nonneg ε]
      exact ⟨r1.trans this, r2.trans this⟩
  exact ⟨(intervalIntegral.norm_integral_le_of_norm_le hL.le
      (ae_of_all _ fun y hy => (pw y hy).1) hbi).trans hint,
    (intervalIntegral.norm_integral_le_of_norm_le hL.le
      (ae_of_all _ fun y hy => (pw y hy).2) hbi).trans hint⟩

end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN

set_option maxHeartbeats 2000000 in
/-- **Dirichlet uniqueness above Γ** under the band hypothesis (B1) only: `w`, `∇w` bounded below
every level. -/
theorem dirichlet_unique_upper_B1 (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ))
    (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
    (hH : IsHelmholtzOn (Dplus f) k w)
    (hrc : IsUPRC (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0)
    (hB : ∀ H' : ℝ, ∃ Cb : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H' → ‖w y‖ ≤ Cb ∧ ‖fderiv ℝ w y‖ ≤ Cb) :
    ∀ x ∈ Dplus f, w x = 0 := by
  obtain ⟨-, hu, ψ, hψ, -, hrep⟩ := hrc
  obtain ⟨Cf, hCf⟩ := hf.2.2.1
  obtain ⟨Bd, hBd⟩ := hf.2.2.2.1
  have hfc : Continuous f := hf.1.continuous
  have hfs : ∀ s, f s ≤ fsup f := RLM.f_le_fsup f hf
  set lo := -Cf
  have hlo : ∀ s, lo ≤ f s := fun s => by have := (abs_le.mp (hCf s)).1; simp only [lo]; linarith
  set H := max (max h (hu + 2)) (fsup f + 1)
  have hHf : fsup f < H := by
    have := le_max_right (max h (hu + 2)) (fsup f + 1); linarith
  have hhH : h ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have huH : hu + 2 ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hloH : lo < H + 1 := by have := hlo 0; have := hfs 0; linarith
  obtain ⟨C, Cs, M, hC, hCs, hM, φc, hineq⟩ := dir_main_ineq f hf k hk w h hh Dw hc hb hH hw hu ψ hψ
    hrep H hHf hhH huH (hB H) lo (lo - 1) hlo (by linarith)
  set φ : ℝ → ℂ := fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1) with hφdef
  obtain ⟨Cb, hCb⟩ := hB (H + 1)
  have Cb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb (pt 0 (H + 1))
    (show f ((pt 0 (H + 1) : R2) 0) < (pt 0 (H + 1) : R2) 1 by simp [pt]; linarith [hfs 0])
    (by simp [pt])).1
  -- step 1: φ ∈ L²
  have hL2 : Integrable fun t => ‖φ t‖ ^ 2 := by
    refine (RLG.lemma32_ginf φ φc.aestronglyMeasurable M hM C
      (Cs * (2 * (2 * Cb ^ 2 * (H + 1 - lo)) + k * (2 * (2 * Cb ^ 2 * (H + 1 - lo))))) 0 hC
      (by have := hloH; positivity) fun A hA => ?_).1
    have sm : ∀ a, _ := fun a => side_small f hfc w hc a (H + 1) lo Cb (hlo a)
      (by linarith [hfs a]) Cb0 fun y hy h1 _ => hCb y hy h1
    obtain ⟨r1, g1⟩ := sm A
    obtain ⟨r2, g2⟩ := sm (-A)
    have := hineq A hA.le
    have sR := (norm_sub_le _ _).trans (add_le_add r1 r2)
    have sG := (norm_sub_le _ _).trans (add_le_add g1 g2)
    have hk2 := mul_le_mul_of_nonneg_left sG hk.le
    have hsum := mul_le_mul_of_nonneg_left (add_le_add sR hk2) hCs
    beta_reduce at this ⊢
    linarith
  -- step 2: decay of w, ∇w at height ≥ δ above Γ
  have hrepall := rep_all f hf k hk w h hh Dw hc hb hH hw hu ψ hψ hrep H hHf hhH huH (hB H) lo
    (lo - 1) hlo (by linarith)
  have dec := conv_decay (fun s => ‖φ s‖) φc.norm.aestronglyMeasurable (fun s => norm_nonneg _) hL2 M hM
  have wsmall : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ y ∈ Dplus f, y 1 ≤ H + 1 →
      δ ≤ y 1 - f (y 0) → T ≤ |y 0| → ‖w y‖ ≤ ε ∧ ‖fderiv ℝ w y‖ ≤ ε := by
    intro δ hδ ε hε
    obtain ⟨CK, hCK, hK⟩ := V_ptb2 k hk f hf.1 Bd hBd lo (fsup f) (lo - 1) hlo hfs (by linarith)
      δ (H + 1) hδ
    obtain ⟨T, hT⟩ := dec (ε / (CK + 1)) (by positivity)
    refine ⟨T, fun y hy hyL hyδ hyT => ?_⟩
    obtain ⟨k1, k2⟩ := hK φ φc.aestronglyMeasurable M hM y hyδ hyL
    have hI := hT (y 0) hyT
    have hI0 : 0 ≤ ∫ s, RLG.kp (y 0 - s) * ‖φ s‖ :=
      integral_nonneg fun s => mul_nonneg (RLG.kp_nonneg _) (norm_nonneg _)
    have hCe : CK * (ε / (CK + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have hb1 : CK * ∫ s, RLG.kp (y 0 - s) * ‖φ s‖ ≤ ε :=
      (mul_le_mul_of_nonneg_left hI hCK).trans hCe
    have wev : w =ᶠ[𝓝 y] fun z => -V k (lo - 1) f φ z := by
      exact (Filter.eventually_of_mem ((Dplus_open f hfc).mem_nhds hy) fun z hz => hrepall z hz)
    refine ⟨by rw [hrepall y hy, norm_neg]; exact k1.trans hb1, ?_⟩
    rw [wev.fderiv_eq, fderiv_fun_neg, norm_neg]
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun e => (k2 e).trans ?_
    calc CK * ‖e‖ * (∫ s, RLG.kp (y 0 - s) * ‖φ s‖) = (CK * ∫ s, RLG.kp (y 0 - s) * ‖φ s‖) * ‖e‖ := by
          ring
      _ ≤ ε * ‖e‖ := mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
  -- step 3: the side terms tend to zero, hence ∫ |φ|² ≤ ε' for all ε'
  have key : ∀ ε' : ℝ, 0 < ε' → ∫ t, ‖φ t‖ ^ 2 ≤ ε' := by
    intro ε' hε'
    set Q := Cs * (1 + k) * 2
    have hQ : 0 ≤ Q := by positivity
    set δ := ε' / (4 * (Q * Cb ^ 2 + 1))
    have hδ : 0 < δ := by positivity
    have hq2 : Q * (2 * Cb ^ 2 * δ) ≤ ε' / 2 := by
      have e : Q * (2 * Cb ^ 2 * δ) = ε' / 2 * (Q * Cb ^ 2 / (Q * Cb ^ 2 + 1)) := by
        simp only [δ]; field_simp; ring
      rw [e]
      have : Q * Cb ^ 2 / (Q * Cb ^ 2 + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    set P1 := Q * (H + 1 - lo)
    have hP1 : 0 ≤ P1 := by positivity
    set ε := min 1 (ε' / (4 * (P1 + 1)))
    have hε : 0 < ε := lt_min one_pos (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hq1 : Q * (2 * ε ^ 2 * (H + 1 - lo)) ≤ ε' / 2 := by
      have h1 : ε * (4 * (P1 + 1)) ≤ ε' := by
        have := min_le_right 1 (ε' / (4 * (P1 + 1))); rw [le_div_iff₀ (by positivity)] at this
        exact this
      have h2 : ε ^ 2 ≤ ε := by nlinarith
      have h3 : Q * (2 * ε ^ 2 * (H + 1 - lo)) = 2 * P1 * ε ^ 2 := by simp only [P1]; ring
      rw [h3]; nlinarith
    obtain ⟨T, hT⟩ := wsmall δ hδ ε hε
    refine (RLG.lemma32_ginf φ φc.aestronglyMeasurable M hM C ε' (max T 0) hC hε'.le
      fun A hA => ?_).2
    have hA0 : 0 ≤ A := (le_max_right _ _).trans hA.le
    have hTA : T ≤ A := (le_max_left _ _).trans hA.le
    have sm : ∀ a, |a| = A → _ := fun a ha => side_small2 f hfc w hc a (H + 1) lo ε Cb δ (hlo a)
      (by linarith [hfs a]) hε.le hδ.le (fun y hy h1 _ => hCb y hy h1)
      (fun y hy h1 h0 h2 => hT y hy h1 (by rw [h0]; linarith) (by rw [h0, ha]; exact hTA))
    obtain ⟨r1, g1⟩ := sm A (abs_of_nonneg hA0)
    obtain ⟨r2, g2⟩ := sm (-A) (by rw [abs_neg, abs_of_nonneg hA0])
    have := hineq A hA0
    have sR := (norm_sub_le _ _).trans (add_le_add r1 r2)
    have sG := (norm_sub_le _ _).trans (add_le_add g1 g2)
    have hk2 := mul_le_mul_of_nonneg_left sG hk.le
    have hsum := mul_le_mul_of_nonneg_left (add_le_add sR hk2) hCs
    have eQ : Cs * (2 * ε ^ 2 * (H + 1 - lo) + 2 * Cb ^ 2 * δ + (2 * ε ^ 2 * (H + 1 - lo) +
        2 * Cb ^ 2 * δ) + k * (2 * ε ^ 2 * (H + 1 - lo) + 2 * Cb ^ 2 * δ +
        (2 * ε ^ 2 * (H + 1 - lo) + 2 * Cb ^ 2 * δ))) =
        Q * (2 * ε ^ 2 * (H + 1 - lo)) + Q * (2 * Cb ^ 2 * δ) := by simp only [Q]; ring
    rw [eQ] at hsum
    beta_reduce at this ⊢
    linarith
  have hint : ∫ t, ‖φ t‖ ^ 2 = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using key ε hε)
      (integral_nonneg fun t => sq_nonneg _)
  have hz := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg _) hL2).mp hint
  have hφ0 : φ = fun _ => 0 := by
    refine (Continuous.ae_eq_iff_eq volume φc continuous_const).mp ?_
    filter_upwards [hz] with t ht
    simpa using ht
  intro x hx
  rw [hrepall x hx]
  have : (fun s => ((1 + deriv f s ^ 2 : ℝ) : ℂ) * Dw (gpt f s) (pt 0 1)) = fun _ => (0:ℂ) := hφ0
  rw [this]
  simp [V]

end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN

/-- below `Γ_h`, the bounds on `w`, `∇w` come from `hb` -/
lemma below_h (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (w : R2 → ℂ) (h : ℝ)
    (Dw : R2 → (R2 →L[ℝ] ℂ)) (hb : IsBC1On (stripPlus f h) w Dw) :
    ∃ C : ℝ, ∀ y ∈ Dplus f, y 1 < h → ‖w y‖ ≤ C ∧ ‖fderiv ℝ w y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb.2
  refine ⟨C, fun y hy hyh => ?_⟩
  have hfc : Continuous f := hf.1.continuous
  set O : Set R2 := {z | f (z 0) < z 1 ∧ z 1 < h}
  have hO : IsOpen O := (Dplus_open f hfc).inter (isOpen_lt (by fun_prop : Continuous fun y : R2 => y 1) continuous_const)
  have hOS : O ⊆ stripPlus f h := fun z hz =>
    ⟨subset_closure (show z ∈ Dplus f from hz.1), fun hu => by
      have : h < z 1 := hu; linarith [hz.2]⟩
  have hyO : y ∈ O := ⟨hy, hyh⟩
  have hyI : y ∈ interior (stripPlus f h) := interior_mono hOS (by rw [hO.interior_eq]; exact hyO)
  obtain ⟨c1, c2⟩ := hC y (interior_subset hyI)
  rw [(hb.1.2.2 y hyI).fderiv]
  exact ⟨c1, c2⟩

/-- **Dirichlet uniqueness above Γ** assuming only that `w` is `BC¹` on every horizontal strip
`h ≤ x₂ ≤ H'` above `Γ_h` (below `Γ_h` this is the hypothesis `hb`). -/
theorem dirichlet_unique_upper_S (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ))
    (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
    (hH : IsHelmholtzOn (Dplus f) k w)
    (hrc : IsUPRC (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0)
    (hS : ∀ H' : ℝ, ∃ C : ℝ, ∀ y : R2, h ≤ y 1 → y 1 ≤ H' → ‖w y‖ ≤ C ∧ ‖fderiv ℝ w y‖ ≤ C) :
    ∀ x ∈ Dplus f, w x = 0 := by
  obtain ⟨C0, hC0⟩ := below_h f hf w h Dw hb
  refine dirichlet_unique_upper_B1 f hf k hk w h hh Dw hc hb hH hrc hw fun H' => ?_
  obtain ⟨C1, hC1⟩ := hS H'
  refine ⟨max C0 C1, fun y hy hyH => ?_⟩
  rcases lt_or_ge (y 1) h with h1 | h1
  · obtain ⟨a, b⟩ := hC0 y hy h1
    exact ⟨a.trans (le_max_left _ _), b.trans (le_max_left _ _)⟩
  · obtain ⟨a, b⟩ := hC1 y h1 hyH
    exact ⟨a.trans (le_max_right _ _), b.trans (le_max_right _ _)⟩

end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN

/-- **Dirichlet uniqueness above Γ** assuming only a *value* bound on each strip `h ≤ x₂ ≤ H'`;
the gradient bound there follows from the Helmholtz interior gradient estimate. -/
theorem dirichlet_unique_upper_V (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ))
    (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
    (hH : IsHelmholtzOn (Dplus f) k w)
    (hrc : IsUPRC (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0)
    (hV : ∀ H' : ℝ, ∃ C : ℝ, ∀ y : R2, h ≤ y 1 → y 1 ≤ H' → ‖w y‖ ≤ C) :
    ∀ x ∈ Dplus f, w x = 0 := by
  obtain ⟨C0, hC0⟩ := below_h f hf w h Dw hb
  have hfs : ∀ s, f s ≤ fsup f := RLM.f_le_fsup f hf
  set r : ℝ := (h - fsup f) / 2 with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  obtain ⟨Cg, hCg⟩ := helmholtz_gradient_estimate k r hr
  have hfc : Continuous f := hf.1.continuous
  refine dirichlet_unique_upper_S f hf k hk w h hh Dw hc hb hH hrc hw fun H' => ?_
  obtain ⟨Cv, hCv⟩ := hV (H' + r)
  refine ⟨max Cv (Cg * max C0 Cv), fun y hy1 hyH => ?_⟩
  have hyD : ∀ z ∈ Metric.closedBall y r, z ∈ Dplus f ∧ z 1 ≤ H' + r ∧ f (z 0) < z 1 := by
    intro z hz
    have h1 : |z 1 - y 1| ≤ r := by
      calc |z 1 - y 1| = |(z - y) 1| := by simp
        _ ≤ ‖z - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - y) 1
        _ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
    have h2 := abs_le.mp h1
    have h3 : f (z 0) < z 1 := by
      have := hfs (z 0); rw [hrdef] at *; linarith
    exact ⟨h3, by linarith, h3⟩
  have hsub : Metric.closedBall y r ⊆ Dplus f := fun z hz => (hyD z hz).1
  have hM : ∀ z ∈ Metric.closedBall y r, ‖w z‖ ≤ max C0 Cv := by
    intro z hz
    obtain ⟨hzD, hz1, -⟩ := hyD z hz
    rcases lt_or_ge (z 1) h with hl | hl
    · exact (hC0 z hzD hl).1.trans (le_max_left _ _)
    · exact (hCv z hl hz1).trans (le_max_right _ _)
  have hopen : IsOpen (Dplus f) := Dplus_open f hfc
  have hg := hCg (Dplus f) w hopen hc hH y _ hsub hM
  exact ⟨(hCv y hy1 (by linarith)).trans (le_max_left _ _), hg.trans (le_max_right _ _)⟩

end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLN

theorem dirichlet_unique_upper_from_slab (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ))
    (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
    (hH : IsHelmholtzOn (Dplus f) k w)
    (hgr : ∃ β C : ℝ, ∀ x ∈ Dplus f, 1 ≤ |x 1| → |x 1| ^ β * ‖w x‖ ≤ C)
    (hrc : IsUPRC (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0) :
    ∀ x ∈ Dplus f, w x = 0 := by
  have hfs : ∀ s, f s ≤ fsup f := RLM.f_le_fsup f hf
  obtain ⟨Cs, hCs⟩ := dirichlet_slab_bound f hf k hk w h hh Dw hc hb hH hgr hrc hw
  obtain ⟨β, C, hC⟩ := hgr
  refine dirichlet_unique_upper_V f hf k hk w h hh Dw hc hb hH hrc hw fun H' => ?_
  have hcont : ContinuousOn (fun t : ℝ => t ^ (-β)) (Icc 1 H') :=
    ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by
      have := ht.1; show t ≠ 0; linarith)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max Cs (|C| * B), fun y hy1 hyH => ?_⟩
  have hyD : y ∈ Dplus f := by
    have := hfs (y 0); show f (y 0) < y 1; linarith
  rcases lt_or_ge (y 1) 1 with hl | hl
  · exact (hCs y hyD hy1 hl).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have h0 : 0 < y 1 := by linarith
    have hab : |y 1| = y 1 := abs_of_pos h0
    have h1 := hC y hyD (by rw [hab]; exact hl)
    rw [hab] at h1
    have hp : 0 < y 1 ^ β := Real.rpow_pos_of_pos h0 β
    have hn : (y 1) ^ (-β) ≤ B := by
      have := hB (y 1) ⟨hl, hyH⟩
      simpa [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos h0 (-β))] using this
    have hpos : 0 < (y 1) ^ (-β) := Real.rpow_pos_of_pos h0 _
    have e : ‖w y‖ = (y 1) ^ (-β) * ((y 1) ^ β * ‖w y‖) := by
      rw [← mul_assoc, ← Real.rpow_add h0, neg_add_cancel, Real.rpow_zero, one_mul]
    rw [e]
    calc (y 1) ^ (-β) * ((y 1) ^ β * ‖w y‖) ≤ B * |C| :=
          mul_le_mul hn (h1.trans (le_abs_self C)) (by positivity) (hpos.le.trans hn)
      _ = |C| * B := mul_comm _ _

end RLN

end



end RSSD

open RSSD MeasureTheory RoughSurfaceScattering in
theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (k : ℝ) (hk : 0 < k)
    (w : R2 → ℂ) (h : ℝ) (hh : fsup f < h) (Dw : R2 → (R2 →L[ℝ] ℂ))
    (hc : ContDiffOn ℝ 2 w (Dplus f)) (hb : IsBC1On (stripPlus f h) w Dw)
    (hH : IsHelmholtzOn (Dplus f) k w)
    (hgr : ∃ β C : ℝ, ∀ x ∈ Dplus f, 1 ≤ |x 1| → |x 1| ^ β * ‖w x‖ ≤ C)
    (hrc : IsUPRC (Dplus f) k w) (hw : ∀ s, w (gpt f s) = 0) :
    ∀ x ∈ Dplus f, w x = 0 :=
  RLN.dirichlet_unique_upper_from_slab f hf k hk w h hh Dw hc hb hH hgr hrc hw
