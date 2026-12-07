-- Prove2me | solution 1 for RoughSurfaceScattering.Gimp_source_uprc_rep
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:35:55.620635+00:00
-- url     : https://prove2.me/submissions/cd3467f6-4482-418e-b3f1-e6402b11dd47

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_69.hex_fc.Thm_RoughSurfaceScattering_phi_helmholtz
import Theorems.hex_d2.hex_d7.Thm_RoughSurfaceScattering_phi_sommerfeld
import Theorems.hex_98.hex_93.Thm_RoughSurfaceScattering_halfplane_dprc_of_sommerfeld
import Theorems.hex_6b.hex_2f.Thm_RoughSurfaceScattering_phi_contDiffOn
import Theorems.hex_f5.hex_d5.Thm_RoughSurfaceScattering_Gimp_helmholtz_x
import Theorems.hex_ce.hex_12.Thm_RoughSurfaceScattering_Gimp_contDiffAt_offdiag
import Theorems.hex_f8.hex_c5.Thm_RoughSurfaceScattering_Gimp_offdiag_decay
import Theorems.hex_e5.hex_0f.Thm_RoughSurfaceScattering_dPhi_line_decay
section

open MeasureTheory Filter Topology Complex
open RoughSurfaceScattering

noncomputable section
namespace PL

def Sq (t : ℝ) : ℂ := ((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ)
def Dn (c t : ℝ) : ℂ := (t : ℂ) - I * (1 + c)
def Nu (c t : ℝ) : ℂ := 1 + (c : ℂ) * (1 + I * t)
def A (c t : ℝ) : ℂ := Nu c t / (Sq t * Dn c t ^ 2)
def A' (c t : ℝ) : ℂ := (1 + I * t) / (Sq t * Dn c t ^ 2) + 2 * I * Nu c t / (Sq t * Dn c t ^ 3)

lemma Sq_norm (t : ℝ) : 1 ≤ ‖Sq t‖ := by
  unfold Sq
  have hb : (t : ℂ) - 2 * I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  apply Real.one_le_rpow _ (by norm_num)
  have := Complex.abs_im_le_norm ((t : ℂ) - 2 * I)
  simp at this; linarith

lemma Sq_ne (t : ℝ) : Sq t ≠ 0 := fun h => by
  have := Sq_norm t; rw [h, norm_zero] at this; linarith

lemma Dn_sq (c t : ℝ) : ‖Dn c t‖ ^ 2 = t ^ 2 + (1 + c) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [Dn]; ring

lemma Dn_ge (c t : ℝ) (hc : -1/2 ≤ c) : 1/2 ≤ ‖Dn c t‖ ∧ t ^ 2 + 1/4 ≤ ‖Dn c t‖ ^ 2 := by
  have h := Dn_sq c t
  constructor
  · nlinarith [norm_nonneg (Dn c t), sq_nonneg t]
  · nlinarith [sq_nonneg t]

lemma Dn_ne (c t : ℝ) (hc : -1/2 ≤ c) : Dn c t ≠ 0 := fun h => by
  have := (Dn_ge c t hc).1; rw [h, norm_zero] at this; linarith

lemma Nu_le (c t : ℝ) (ht : 0 ≤ t) : ‖Nu c t‖ ≤ 1 + |c| * (1 + t) := by
  unfold Nu
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht]

lemma quot_le (N S D : ℂ) (n : ℕ) (hS : 1 ≤ ‖S‖) (hD : D ≠ 0) :
    ‖N / (S * D ^ n)‖ ≤ ‖N‖ / ‖D‖ ^ n := by
  rw [norm_div, norm_mul, norm_pow]
  have hD' : 0 < ‖D‖ ^ n := pow_pos (norm_pos_iff.mpr hD) n
  apply div_le_div_of_nonneg_left (norm_nonneg _) hD'
  nlinarith

lemma A_le (c t : ℝ) (ht : 0 ≤ t) (hc : -1/2 ≤ c) (hc' : c ≤ 3/2) : ‖A c t‖ ≤ 15 := by
  obtain ⟨h1, h2⟩ := Dn_ge c t hc
  have hN := Nu_le c t ht
  have hca : |c| ≤ 3/2 := abs_le.mpr ⟨by linarith, hc'⟩
  refine (quot_le _ _ _ 2 (Sq_norm t) (Dn_ne c t hc)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hca (by linarith : (0:ℝ) ≤ 1 + t)]

lemma A'_le (c t : ℝ) (ht : 0 ≤ t) (hc : -1/2 ≤ c) (hc' : c ≤ 3/2) : ‖A' c t‖ ≤ 75 := by
  obtain ⟨h1, h2⟩ := Dn_ge c t hc
  have hN := Nu_le c t ht
  have hca : |c| ≤ 3/2 := abs_le.mpr ⟨by linarith, hc'⟩
  have hD := Dn_ne c t hc
  unfold A'
  refine (norm_add_le _ _).trans ?_
  have e1 := quot_le (1 + I * t) _ _ 2 (Sq_norm t) hD
  have e2 := quot_le (2 * I * Nu c t) _ _ 3 (Sq_norm t) hD
  have n1 : ‖(1 : ℂ) + I * t‖ ≤ 1 + t := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht]
  have n2 : ‖2 * I * Nu c t‖ ≤ 2 * (1 + |c| * (1 + t)) := by
    rw [norm_mul, norm_mul, Complex.norm_I]; norm_num; linarith
  have b1 : ‖(1 : ℂ) + I * t‖ / ‖Dn c t‖ ^ 2 ≤ 15 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have b2 : ‖2 * I * Nu c t‖ / ‖Dn c t‖ ^ 3 ≤ 60 := by
    rw [div_le_iff₀ (by positivity)]
    have : ‖Dn c t‖ ^ 3 ≥ 1/2 * ‖Dn c t‖ ^ 2 := by nlinarith [norm_nonneg (Dn c t)]
    nlinarith [mul_le_mul_of_nonneg_right hca (by linarith : (0:ℝ) ≤ 1 + t)]
  linarith [e1.trans b1, e2.trans b2]

lemma A_hasDerivAt (c t : ℝ) (hc : -1/2 ≤ c) : HasDerivAt (fun c => A c t) (A' c t) c := by
  have hD := Dn_ne c t hc
  have hS := Sq_ne t
  have hN : HasDerivAt (fun c : ℝ => Nu c t) (1 + I * t) c := by
    unfold Nu
    have := ((hasDerivAt_id c).ofReal_comp).mul_const (1 + I * (t : ℂ))
    simpa using this.const_add 1
  have hDd : HasDerivAt (fun c : ℝ => Dn c t) (-I) c := by
    unfold Dn
    have := (((hasDerivAt_id c).ofReal_comp).const_add 1).const_mul I
    simpa using this.const_sub (t : ℂ)
  have hden := (hDd.pow 2).const_mul (Sq t)
  have := hN.div hden (mul_ne_zero hS (pow_ne_zero 2 hD))
  have e : A' c t = ((1 + I * t) * (Sq t * Dn c t ^ 2) - Nu c t * (Sq t * ((2:ℕ) * Dn c t ^ (2 - 1) * -I))) /
      (Sq t * Dn c t ^ 2) ^ 2 := by
    unfold A'
    field_simp
    push_cast
    ring
  rw [e]
  exact this

end PL

end

section

open MeasureTheory Filter Topology Complex
open RoughSurfaceScattering

noncomputable section
namespace PL

def u (ρ t : ℝ) : ℝ := t ^ (-(1 / 2 : ℝ)) * Real.exp (-ρ * t)
def L1 : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (1 : ℂ)
def L2 : ℝ × ℝ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1 : ℂ)
def F (p : ℝ × ℝ) (t : ℝ) : ℂ := (u p.1 t : ℂ) * A p.2 t
def Fx (p : ℝ × ℝ) (t : ℝ) : ℂ := ((-(t * u p.1 t) : ℝ) : ℂ) * A p.2 t
def Fy (p : ℝ × ℝ) (t : ℝ) : ℂ := (u p.1 t : ℂ) * A' p.2 t
def F' (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ →L[ℝ] ℂ := Fx p t • L1 + Fy p t • L2
def g (p : ℝ × ℝ) : ℂ := ∫ t in Set.Ioi 0, F p t

lemma L1_norm : ‖L1‖ ≤ 1 := by
  unfold L1; rw [ContinuousLinearMap.norm_smulRight_apply, norm_one, mul_one]
  exact ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
lemma L2_norm : ‖L2‖ ≤ 1 := by
  unfold L2; rw [ContinuousLinearMap.norm_smulRight_apply, norm_one, mul_one]
  exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ

lemma u_hasDerivAt (ρ t : ℝ) : HasDerivAt (fun ρ => u ρ t) (-(t * u ρ t)) ρ := by
  have h1 : HasDerivAt (fun ρ : ℝ => -ρ * t) (-t) ρ := by
    simpa using ((hasDerivAt_id ρ).neg.mul_const t)
  have h2 := (h1.exp).const_mul (t ^ (-(1 / 2 : ℝ)))
  unfold u
  exact h2.congr_deriv (by ring)

lemma F_hasFDerivAt (p : ℝ × ℝ) (t : ℝ) (hc : -1/2 ≤ p.2) :
    HasFDerivAt (fun q => F q t) (F' p t) p := by
  have hu := ((u_hasDerivAt p.1 t).ofReal_comp.hasFDerivAt).comp p (hasFDerivAt_fst (p := p))
  have hA := ((A_hasDerivAt p.2 t hc).hasFDerivAt).comp p (hasFDerivAt_snd (p := p))
  have e : (((fun y => ((u y t : ℝ) : ℂ)) ∘ Prod.fst) p •
        (ContinuousLinearMap.toSpanSingleton ℝ (A' p.2 t)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ |>.comp (ContinuousLinearMap.id ℝ _) |> fun _ => ContinuousLinearMap.snd ℝ ℝ ℝ) +
      ((fun c => A c t) ∘ Prod.snd) p •
        (ContinuousLinearMap.toSpanSingleton ℝ ((-(t * u p.1 t) : ℝ) : ℂ)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) = F' p t := by
    ext <;> simp [F', Fx, Fy, L1, L2] <;> ring
  exact (hu.mul hA).congr_fderiv e

lemma half_eq (t : ℝ) (ht : 0 < t) : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
  conv_lhs => arg 1; rw [← Real.rpow_one t]
  rw [← Real.rpow_add ht]; norm_num

lemma u_nonneg (ρ t : ℝ) (ht : 0 < t) : 0 ≤ u ρ t := by
  unfold u; positivity

lemma u_le (ρ b t : ℝ) (ht : 0 < t) (hb : b ≤ ρ) :
    u ρ t ≤ t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t) := by
  unfold u; gcongr

lemma F_le (p : ℝ × ℝ) (t : ℝ) (ht : 0 < t) (hc : -1/2 ≤ p.2) (hc' : p.2 ≤ 3/2) :
    ‖F p t‖ ≤ 15 * u p.1 t := by
  unfold F; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (u_nonneg _ _ ht)]
  have := A_le p.2 t ht.le hc hc'
  nlinarith [u_nonneg p.1 t ht]

lemma Fx_le (p : ℝ × ℝ) (t : ℝ) (ht : 0 < t) (hc : -1/2 ≤ p.2) (hc' : p.2 ≤ 3/2) :
    ‖Fx p t‖ ≤ 15 * (t ^ (1 / 2 : ℝ) * Real.exp (-p.1 * t)) := by
  unfold Fx; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have e : |-(t * u p.1 t)| = t ^ (1 / 2 : ℝ) * Real.exp (-p.1 * t) := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg ht.le (u_nonneg _ _ ht)), u, ← mul_assoc, half_eq t ht]
  rw [e]
  have := A_le p.2 t ht.le hc hc'
  have : 0 ≤ t ^ (1 / 2 : ℝ) * Real.exp (-p.1 * t) := by positivity
  nlinarith

lemma Fy_le (p : ℝ × ℝ) (t : ℝ) (ht : 0 < t) (hc : -1/2 ≤ p.2) (hc' : p.2 ≤ 3/2) :
    ‖Fy p t‖ ≤ 75 * u p.1 t := by
  unfold Fy; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (u_nonneg _ _ ht)]
  have := A'_le p.2 t ht.le hc hc'
  nlinarith [u_nonneg p.1 t ht]

lemma F'_le (p : ℝ × ℝ) (t : ℝ) (ht : 0 < t) (hc : -1/2 ≤ p.2) (hc' : p.2 ≤ 3/2) :
    ‖F' p t‖ ≤ 15 * (t ^ (1 / 2 : ℝ) * Real.exp (-p.1 * t)) + 75 * u p.1 t := by
  unfold F'
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) L1_norm).trans (Fx_le p t ht hc hc')
  · rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) L2_norm).trans (Fy_le p t ht hc hc')

lemma int_rpow (s b : ℝ) (hs : -1 < s) (hb : 0 < b) :
    IntegrableOn (fun t => t ^ s * Real.exp (-b * t)) (Set.Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hs one_pos hb
  simpa using this

lemma int_rpow_eq (s b : ℝ) (hs : -1 < s) (hb : 0 < b) :
    ∫ t in Set.Ioi 0, t ^ s * Real.exp (-b * t) = b ^ (-(s + 1)) * Real.Gamma (s + 1) := by
  have := integral_rpow_mul_exp_neg_mul_rpow (p := 1) one_pos hs hb
  simpa using this

lemma F_meas (p : ℝ × ℝ) : Measurable (F p) := by
  unfold F u A Nu Sq Dn; fun_prop

lemma F'_meas (p : ℝ × ℝ) : Measurable (F' p) := by
  unfold F' Fx Fy u A A' Nu Sq Dn; fun_prop

lemma g_hasFDerivAt (p0 : ℝ × ℝ) (hρ : 0 < p0.1) (hc : 0 ≤ p0.2) (hc' : p0.2 ≤ 1) :
    HasFDerivAt g (∫ t in Set.Ioi 0, F' p0 t) p0 := by
  set ε := min (p0.1 / 2) (1 / 2) with hε
  have hε0 : 0 < ε := by positivity
  have hball : ∀ p ∈ Metric.ball p0 ε, p0.1 / 2 ≤ p.1 ∧ -1/2 ≤ p.2 ∧ p.2 ≤ 3/2 := by
    intro p hp
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have h1 := (norm_fst_le (p - p0)).trans_lt hp
    have h2 := (norm_snd_le (p - p0)).trans_lt hp
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at h1 h2
    have e1 : ε ≤ p0.1 / 2 := min_le_left _ _
    have e2 : ε ≤ 1 / 2 := min_le_right _ _
    refine ⟨?_, ?_, ?_⟩ <;> [skip; skip; skip] <;>
      cases abs_lt.mp h1 <;> cases abs_lt.mp h2 <;> linarith
  set b := p0.1 / 2
  have hb : 0 < b := by positivity
  let bound : ℝ → ℝ := fun t =>
    15 * (t ^ (1 / 2 : ℝ) * Real.exp (-b * t)) + 75 * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-b * t))
  have hbi : IntegrableOn bound (Set.Ioi 0) :=
    ((int_rpow _ b (by norm_num) hb).const_mul 15).add ((int_rpow _ b (by norm_num) hb).const_mul 75)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := bound)
    (Metric.ball_mem_nhds p0 hε0) (Eventually.of_forall fun p => (F_meas p).aestronglyMeasurable)
    ?_ (F'_meas p0).aestronglyMeasurable ?_ hbi ?_
  · refine Integrable.mono' ((int_rpow (-(1 / 2)) p0.1 (by norm_num) hρ).const_mul 15)
      (F_meas p0).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    exact F_le p0 t ht (by linarith) (by linarith)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht p hp => ?_)
    obtain ⟨h1, h2, h3⟩ := hball p hp
    refine (F'_le p t ht h2 h3).trans ?_
    have ht' : (0:ℝ) < t := ht
    have : Real.exp (-p.1 * t) ≤ Real.exp (-b * t) := by gcongr
    have hu := u_le p.1 b t ht' h1
    simp only [bound]
    gcongr
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht p hp => ?_)
    exact F_hasFDerivAt p t (hball p hp).2.1

end PL

end

section

open MeasureTheory Filter Topology Complex
open RoughSurfaceScattering

noncomputable section
namespace PL

lemma norm1_le (w : R2) : |w 1| ≤ ‖w‖ := by
  have := PiLp.norm_apply_le w 1
  rwa [Real.norm_eq_abs] at this

lemma polar (k : ℝ) (w : R2) (hw : 0 < w 1) :
    Pimp k 1 w = Complex.exp (Complex.I * k * ‖w‖) / Real.pi * g (k * ‖w‖, w 1 / ‖w‖) := by
  have hr : 0 < ‖w‖ := lt_of_lt_of_le hw ((le_abs_self _).trans (norm1_le w))
  have hc : 0 ≤ w 1 / ‖w‖ := by positivity
  have hD := Dn_ne (w 1 / ‖w‖) 0 (by linarith)
  unfold Pimp g
  simp only [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have hD := Dn_ne (w 1 / ‖w‖) t (by linarith)
  have hS := Sq_ne t
  have hrc : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hD2 : (‖w‖ : ℂ) * t - I * (‖w‖ + w 1) ≠ 0 := by
    have : (‖w‖ : ℂ) * t - I * (‖w‖ + w 1) = ‖w‖ * Dn (w 1 / ‖w‖) t := by
      unfold Dn; push_cast; field_simp
    rw [this]; exact mul_ne_zero hrc hD
  simp only [F, u, A, Nu, Dn] at hD ⊢
  unfold Sq at hS ⊢
  rw [show -(k * ‖w‖) * t = -k * ‖w‖ * t by ring]
  push_cast at hD ⊢
  simp only [one_mul]
  field_simp

lemma u_int (ρ : ℝ) (hρ : 0 < ρ) : IntegrableOn (fun t => u ρ t) (Set.Ioi 0) :=
  int_rpow _ ρ (by norm_num) hρ

lemma u_int_eq (ρ : ℝ) (hρ : 0 < ρ) :
    ∫ t in Set.Ioi 0, u ρ t = ρ ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi := by
  have := int_rpow_eq (-(1 / 2)) ρ (by norm_num) hρ
  unfold u; rw [this]; norm_num [Real.Gamma_one_half_eq]

lemma v_int_eq (ρ : ℝ) (hρ : 0 < ρ) :
    ∫ t in Set.Ioi 0, t ^ (1 / 2 : ℝ) * Real.exp (-ρ * t) =
      ρ ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2) := by
  have := int_rpow_eq (1 / 2) ρ (by norm_num) hρ
  rw [this]
  have hG : Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2 := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  rw [hG]; norm_num

lemma g_le (p : ℝ × ℝ) (hρ : 0 < p.1) (hc : -1/2 ≤ p.2) (hc' : p.2 ≤ 3/2) :
    ‖g p‖ ≤ 15 * Real.sqrt Real.pi * p.1 ^ (-(1 / 2 : ℝ)) := by
  unfold g
  refine (norm_integral_le_of_norm_le ((u_int p.1 hρ).const_mul 15) ?_).trans ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => F_le p t ht hc hc')
  · rw [integral_const_mul, u_int_eq _ hρ]; ring_nf; rfl

lemma F'_int (p : ℝ × ℝ) (hρ : 0 < p.1) (hc : -1/2 ≤ p.2) (hc' : p.2 ≤ 3/2) :
    IntegrableOn (F' p) (Set.Ioi 0) :=
  Integrable.mono' ((((int_rpow (1/2) p.1 (by norm_num) hρ).const_mul 15)).add
      ((u_int p.1 hρ).const_mul 75)) (F'_meas p).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => F'_le p t ht hc hc'))

lemma Dg_le (p : ℝ × ℝ) (hρ : 0 < p.1) (hc : -1/2 ≤ p.2) (hc' : p.2 ≤ 3/2) :
    ‖∫ t in Set.Ioi 0, F' p t‖ ≤
      15 * (p.1 ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2)) +
        75 * (p.1 ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi) := by
  have hi := (((int_rpow (1/2) p.1 (by norm_num) hρ).const_mul 15)).add
      ((u_int p.1 hρ).const_mul 75)
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => F'_le p t ht hc hc')
  · simp only [Pi.add_apply]
    rw [integral_add ((int_rpow (1/2) p.1 (by norm_num) hρ).const_mul 15)
      ((u_int p.1 hρ).const_mul 75), integral_const_mul, integral_const_mul,
      v_int_eq _ hρ, u_int_eq _ hρ]

lemma Dg_rad (p : ℝ × ℝ) (hρ : 0 < p.1) (hc : -1/2 ≤ p.2) (hc' : p.2 ≤ 3/2) :
    ‖(∫ t in Set.Ioi 0, F' p t) (1, 0)‖ ≤ 15 * (p.1 ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2)) := by
  rw [ContinuousLinearMap.integral_apply (F'_int p hρ hc hc')]
  have e : ∀ t, F' p t (1, 0) = Fx p t := fun t => by simp [F', L1, L2]
  simp only [e]
  refine (norm_integral_le_of_norm_le ((int_rpow (1/2) p.1 (by norm_num) hρ).const_mul 15) ?_).trans ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t ht => Fx_le p t ht hc hc')
  · rw [integral_const_mul, v_int_eq _ hρ]

end PL

end

section

open MeasureTheory Filter Topology Complex
open RoughSurfaceScattering

noncomputable section
namespace PL

def Nn (w : R2) : R2 →L[ℝ] ℝ := ‖w‖⁻¹ • innerSL ℝ w

lemma norm_hasFDerivAt (w : R2) (hw : w ≠ 0) : HasFDerivAt (fun x : R2 => ‖x‖) (Nn w) w := by
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h := (hasStrictFDerivAt_norm_sq w).hasFDerivAt.sqrt (pow_ne_zero 2 hr.ne')
  have e : (fun y : R2 => √(‖y‖ ^ 2)) = fun x => ‖x‖ := funext fun y => Real.sqrt_sq (norm_nonneg _)
  rw [e, Real.sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext v; simp [Nn]; field_simp

lemma Nn_norm (w : R2) : ‖Nn w‖ ≤ 1 := by
  unfold Nn; rw [norm_smul, innerSL_apply_norm, norm_inv, norm_norm]
  rcases eq_or_ne ‖w‖ 0 with h | h
  · simp [h]
  · rw [inv_mul_cancel₀ h]

lemma Nn_self (w : R2) (hw : w ≠ 0) : Nn w (‖w‖⁻¹ • w) = 1 := by
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  simp [Nn, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

def pr1 : R2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

lemma pr1_norm : ‖pr1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    have := PiLp.norm_apply_le x 1
    simpa [pr1] using this

lemma tss_comp (a : ℂ) (L : R2 →L[ℝ] ℝ) :
    ‖(ContinuousLinearMap.toSpanSingleton ℝ a).comp L‖ ≤ ‖a‖ * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, norm_smul,
    Real.norm_eq_abs]
  have := ContinuousLinearMap.le_opNorm L x
  rw [Real.norm_eq_abs] at this
  nlinarith [norm_nonneg a]

theorem P_far_rho (k : ℝ) (hk : 0 < k) (w : R2) (hw : 0 < w 1) (hr1 : 1 ≤ ‖w‖) :
    ‖Pimp k 1 w‖ ≤ (1 / Real.pi) * (15 * Real.sqrt Real.pi * (k * ‖w‖) ^ (-(1 / 2 : ℝ))) ∧
    ‖fderiv ℝ (Pimp k 1) w‖ ≤
      (1 / Real.pi) * ((15 * ((k * ‖w‖) ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2)) +
        75 * ((k * ‖w‖) ^ (-(1 / 2 : ℝ)) * Real.sqrt Real.pi)) * (k + 2)) +
      15 * Real.sqrt Real.pi * (k * ‖w‖) ^ (-(1 / 2 : ℝ)) * (k / Real.pi) ∧
    ‖fderiv ℝ (Pimp k 1) w (‖w‖⁻¹ • w) - I * k * Pimp k 1 w‖ ≤
      (1 / Real.pi) * k * (15 * ((k * ‖w‖) ^ (-(3 / 2 : ℝ)) * (Real.sqrt Real.pi / 2))) := by
  have hr : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.mp hr
  set r := ‖w‖ with hrdef
  have hc0 : 0 ≤ w 1 * r⁻¹ := by positivity
  have hc1 : w 1 * r⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hr]; exact (le_abs_self _).trans (norm1_le w)
  have hρ : 0 < k * r := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  -- the polar form near w
  let Ψ : R2 → ℂ := fun x => Complex.exp (I * k * ‖x‖) / Real.pi * g (k * ‖x‖, x 1 * ‖x‖⁻¹)
  have hpol : ∀ x : R2, 0 < x 1 → Pimp k 1 x = Ψ x := fun x hx => by
    rw [polar k x hx, div_eq_mul_inv (x 1)]
  have hopen : IsOpen {x : R2 | 0 < x 1} := isOpen_lt continuous_const (by fun_prop)
  have hev : Pimp k 1 =ᶠ[𝓝 w] Ψ :=
    Filter.eventually_of_mem (hopen.mem_nhds hw) fun x hx => hpol x hx
  have hEn : ‖Complex.exp (I * k * r) / Real.pi‖ = 1 / Real.pi := by
    rw [norm_div, show I * k * r = ((k * r : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  -- derivatives
  have hn := norm_hasFDerivAt w hw0
  have hp1 : HasFDerivAt (fun x : R2 => x 1) pr1 w := pr1.hasFDerivAt
  have hinv := (hasDerivAt_inv hr.ne').comp_hasFDerivAt w hn
  have hcd := hp1.mul hinv
  have hm := (hn.const_mul k).prodMk hcd
  have hG := (g_hasFDerivAt (k * r, w 1 * r⁻¹) hρ hc0 hc1).comp w hm
  have he : HasDerivAt (fun s : ℝ => Complex.exp (I * k * s) / Real.pi)
      (I * k * Complex.exp (I * k * r) / Real.pi) r := by
    have := (((hasDerivAt_id r).ofReal_comp.const_mul (I * k)).cexp).div_const (Real.pi : ℂ)
    refine this.congr_deriv ?_
    simp; ring
  have hE := he.hasFDerivAt.comp w hn
  have hΨ := hE.mul hG
  have hfd : fderiv ℝ (Pimp k 1) w = _ := (hev.fderiv_eq).trans hΨ.fderiv
  set Dg := ∫ t in Set.Ioi 0, F' (k * r, w 1 * r⁻¹) t with hDg
  have hgb := g_le (k * r, w 1 * r⁻¹) hρ (by linarith) (by linarith)
  have hDgb := Dg_le (k * r, w 1 * r⁻¹) hρ (by linarith) (by linarith)
  have hDgr := Dg_rad (k * r, w 1 * r⁻¹) hρ (by linarith) (by linarith)
  simp only at hgb hDgb hDgr
  have hPw : Pimp k 1 w = Complex.exp (I * k * r) / Real.pi * g (k * r, w 1 * r⁻¹) := hpol w hw
  refine ⟨?_, ?_, ?_⟩
  · rw [hPw, norm_mul, hEn]; gcongr
  · rw [hfd]
    -- bound the derivative of the inner map
    have hDc : ‖w 1 • ((-(r ^ 2)⁻¹) • Nn w) + (r⁻¹) • pr1‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_neg, abs_inv, abs_of_pos (by positivity : 0 < r ^ 2), abs_inv, abs_of_pos hr]
      have h1 := Nn_norm w
      have h2 := pr1_norm
      have h3 : |w 1| ≤ r := norm1_le w
      have h4 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
      have h5 : |w 1| * (r ^ 2)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by positivity)]; nlinarith
      have : |w 1| * ((r ^ 2)⁻¹ * ‖Nn w‖) ≤ 1 := by
        rw [← mul_assoc]; exact (mul_le_of_le_one_right (by positivity) h1).trans h5
      have : r⁻¹ * ‖pr1‖ ≤ 1 := (mul_le_of_le_one_right (by positivity) h2).trans h4
      linarith
    have hDm : ‖(k • Nn w).prod (w 1 • ((-(r ^ 2)⁻¹) • Nn w) + (r⁻¹) • pr1)‖ ≤ k + 2 := by
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
      refine max_le ?_ (hDc.trans (by linarith))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
      nlinarith [Nn_norm w]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      simp only [Function.comp]
      rw [hEn]
      gcongr
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hDgb hDm (norm_nonneg _)
        (by positivity))
    · rw [norm_smul]
      simp only [Function.comp]
      gcongr
      · exact hgb
      refine (tss_comp _ _).trans ?_
      have : ‖I * k * Complex.exp (I * k * r) / Real.pi‖ = k / Real.pi := by
        rw [mul_div_assoc, norm_mul, hEn, norm_mul, Complex.norm_I, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hk]; ring
      rw [this]
      have := Nn_norm w
      have : 0 ≤ k / Real.pi := by positivity
      nlinarith
  · rw [hfd]
    have hv1 : Nn w (r⁻¹ • w) = 1 := Nn_self w hw0
    have hpv : pr1 (r⁻¹ • w) = r⁻¹ * w 1 := by simp [pr1]
    have hDmv : ((k • Nn w).prod (w 1 • ((-(r ^ 2)⁻¹) • Nn w) + (r⁻¹) • pr1)) (r⁻¹ • w) =
        k • ((1 : ℝ), (0 : ℝ)) := by
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, hv1, hpv, smul_eq_mul]
      ext <;> simp <;> field_simp <;> ring
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, hDmv, ContinuousLinearMap.toSpanSingleton_apply, hv1,
      map_smul, Function.comp, one_smul]
    have hNw : Nn w w = r := by
      have := hv1; rw [map_smul, smul_eq_mul] at this; field_simp at this; linarith
    have hDmw : ((k • Nn w).prod (w 1 • ((-(r ^ 2)⁻¹) • Nn w) + (r⁻¹) • pr1)) w =
        (k * r) • ((1 : ℝ), (0 : ℝ)) := by
      have h := hDmv; rw [map_smul] at h
      calc _ = r • (r⁻¹ • ((k • Nn w).prod (w 1 • ((-(r ^ 2)⁻¹) • Nn w) + (r⁻¹) • pr1)) w) := by
            rw [smul_inv_smul₀ hr.ne']
        _ = _ := by rw [h, smul_smul, mul_comm r k]
    rw [hDmw, map_smul, hNw]
    change ‖r⁻¹ • ((Complex.exp (I * k * r) / Real.pi) • ((k * r) • Dg (1, 0)) +
        g (k * r, w 1 * r⁻¹) • r • (I * k * Complex.exp (I * k * r) / Real.pi)) -
        I * k * Pimp k 1 w‖ ≤ _
    rw [hPw]
    have key : r⁻¹ • ((Complex.exp (I * k * r) / Real.pi) • ((k * r) • Dg (1, 0)) +
        g (k * r, w 1 * r⁻¹) • r • (I * k * Complex.exp (I * k * r) / Real.pi)) -
        I * k * (Complex.exp (I * k * r) / Real.pi * g (k * r, w 1 * r⁻¹)) =
        (Complex.exp (I * k * r) / Real.pi) * ((k : ℂ) * Dg (1, 0)) := by
      have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      simp only [Complex.real_smul, smul_eq_mul]; push_cast; field_simp; ring
    rw [key, norm_mul, hEn, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk,
      mul_assoc]
    gcongr

end PL

end

section

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering

end

section

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering

end

section

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering

end

section

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering

lemma harmonic_le_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

lemma harmonic_nonneg' (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact Finset.sum_nonneg fun i _ => by positivity

/-- Coefficients of `J₀(x) = P_J((x/2)²)`. -/
noncomputable def cJ (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((m.factorial : ℝ) ^ 2)

/-- Coefficients of the series part of `Y₀`: `∑ (-1)^m H_{m+1} (x/2)^{2(m+1)}/((m+1)!)² =
t · P_S(t)` with `t = (x/2)²`. -/
noncomputable def cS (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (harmonic (m + 1) : ℝ) / (((m + 1).factorial : ℝ) ^ 2)

noncomputable def PJ (t : ℝ) : ℝ := ∑' m, cJ m * t ^ m
noncomputable def PS (t : ℝ) : ℝ := ∑' m, cS m * t ^ m

lemma fact_sq_ge (m : ℕ) : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  nlinarith

lemma besselJ0_eq (x : ℝ) : besselJ0 x = PJ ((x / 2) ^ 2) := by
  unfold besselJ0 PJ cJ
  congr 1; funext m
  rw [← pow_mul]; ring

lemma besselY0_eq (x : ℝ) :
    besselY0 x = 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
      PJ ((x / 2) ^ 2) + 2 / Real.pi * ((x / 2) ^ 2 * PS ((x / 2) ^ 2)) := by
  unfold besselY0
  rw [besselJ0_eq]
  congr 2
  unfold PS cS
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [← pow_mul, pow_succ]; ring

/-- `t = (k|y|/2)²`. -/
noncomputable def tq (k : ℝ) (y : R2) : ℝ := (k * ‖y‖ / 2) ^ 2

/-- Smooth factor in front of the logarithmic singularity: `a(y) = J₀(k|y|)`. -/
noncomputable def aF (k : ℝ) (y : R2) : ℂ := (PJ (tq k y) : ℂ)

/-- Smooth remainder `b(y)` of `Φ_k`. -/
noncomputable def bF (k : ℝ) (y : R2) : ℂ :=
  (Complex.I / 4 - (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (PJ (tq k y) : ℂ) - (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)

/-- `Φ_k(x,z) = a(x-z) Φ₀(x,z) + b(x-z)` away from the source point. -/
lemma phi_decomp (k : ℝ) (hk : 0 < k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bF k (x - z) := by
  have hr : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hlog : Real.log (k * ‖x - z‖ / 2) = Real.log ‖x - z‖ + Real.log (k / 2) := by
    rw [show k * ‖x - z‖ / 2 = ‖x - z‖ * (k / 2) by ring,
      Real.log_mul hr.ne' (by positivity)]
  have hlog2 : Real.log (1 / ‖x - z‖) = -Real.log ‖x - z‖ := by rw [one_div, Real.log_inv]
  simp only [Phi, hk.ne', if_false, if_true, hankel01, aF, bF, tq]
  rw [besselJ0_eq, besselY0_eq, hlog, hlog2]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


lemma abs_cJ_le (m : ℕ) : |cJ m| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge m)

lemma aF_eq (k : ℝ) (w : R2) : aF k w = (PJ (k ^ 2 / 4 * ‖w‖ ^ 2) : ℂ) := by
  unfold aF tq; congr 2; ring

lemma phi0_eq (x z : R2) :
    Phi 0 x z = ((-(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Phi, if_true]
  congr 1
  rw [Real.log_pow, one_div, one_div, Real.log_inv]; push_cast; field_simp; ring

end

section

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering

noncomputable def Pser (c : ℕ → ℝ) (s : ℝ) : ℝ := ∑' m, c m * s ^ m

def Entire (c : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 ≤ r → Summable fun m => |c m| * r ^ m

def Dco (c : ℕ → ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) * c (m + 1)

def Sh (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => c m

lemma Entire.summable {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : Summable fun m => c m * s ^ m :=
  Summable.of_norm_bounded (hc |s| (abs_nonneg _)) fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

lemma Entire.dco {c : ℕ → ℝ} (hc : Entire c) : Entire (Dco c) := by
  intro r hr
  have h := (summable_nat_add_iff 1).mpr (hc (2 * (r + 1)) (by positivity))
  refine h.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  simp only [_root_.Dco]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
  have h1 : ((m : ℝ) + 1) ≤ 2 ^ (m + 1) := by
    have := Nat.lt_two_pow_self (n := m + 1)
    exact_mod_cast this.le
  have h2 : r ^ m ≤ (r + 1) ^ (m + 1) :=
    (pow_le_pow_left₀ hr (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
  calc ((m : ℝ) + 1) * |c (m + 1)| * r ^ m = |c (m + 1)| * (((m : ℝ) + 1) * r ^ m) := by ring
    _ ≤ |c (m + 1)| * (2 ^ (m + 1) * (r + 1) ^ (m + 1)) := by gcongr
    _ = |c (m + 1)| * (2 * (r + 1)) ^ (m + 1) := by rw [mul_pow]

lemma Entire.sh {c : ℕ → ℝ} (hc : Entire c) : Entire (Sh c) := by
  intro r hr
  rw [← summable_nat_add_iff 1]
  refine ((hc r hr).mul_left r).congr fun m => ?_
  simp only [_root_.Sh, pow_succ]; ring

lemma mul_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : s * Pser c s = Pser (Sh c) s := by
  unfold Pser
  rw [(hc.sh.summable s).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Sh, zero_mul, zero_add]
  congr 1; funext m; ring

lemma hasDerivAt_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) :
    HasDerivAt (Pser c) (Pser (Dco c) s) s := by
  set R := |s| + 1
  have hR : 0 < R := by positivity
  have hsum : Summable fun m => |c m| * ((m : ℝ) * R ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine (hc.dco R hR.le).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
    push_cast; ring
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun m y => c m * y ^ m)
    (g' := fun m y => c m * ((m : ℝ) * y ^ (m - 1))) hsum isOpen_ball (convex_ball 0 R).isPreconnected
    (fun m y _ => (hasDerivAt_pow m y).const_mul (c m))
    (fun m y hy => by
      rw [mem_ball, dist_zero_right] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      gcongr
      exact hy.le)
    (mem_ball_self hR) (hc.summable 0)
    (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have hs' : Summable fun m => c m * ((m : ℝ) * s ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine ((hc.dco).summable s).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]; push_cast; ring
  have e : (∑' m, c m * ((m : ℝ) * s ^ (m - 1))) = Pser (Dco c) s := by
    rw [hs'.tsum_eq_zero_add]
    simp only [Pser, Dco, Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1; funext m; push_cast; ring
  rw [← e]; exact h

lemma entire_of_le (c : ℕ → ℝ) (h : ∀ m, |c m| ≤ 1 / (m.factorial : ℝ)) : Entire c := by
  intro r hr
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun m => by positivity) fun m => ?_
  calc |c m| * r ^ m ≤ 1 / (m.factorial : ℝ) * r ^ m := by gcongr; exact h m
    _ = r ^ m / m.factorial := by ring

lemma entire_cJ : Entire cJ := entire_of_le cJ abs_cJ_le

lemma entire_cS : Entire cS := by
  refine entire_of_le cS fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hH := harmonic_le_self (m + 1)
  have hH0 := harmonic_nonneg' (m + 1)
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  push_cast at hH
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  rw [div_le_div_iff₀ (by positivity) hf]
  have : (harmonic (m + 1) : ℝ) * m.factorial ≤ ((m : ℝ) + 1) * m.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hX : (1 : ℝ) ≤ ((m : ℝ) + 1) * m.factorial := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hX (by linarith : (0:ℝ) ≤ ((m : ℝ) + 1) * m.factorial)]

end

section

open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering

end

section

open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering

noncomputable def PJ1 : ℝ → ℝ := Pser (Dco cJ)
noncomputable def Qs : ℝ → ℝ := Pser (Sh cS)
noncomputable def Q1 : ℝ → ℝ := Pser (Dco (Sh cS))

lemma hasDerivAt_PJ (s : ℝ) : HasDerivAt PJ (PJ1 s) s := hasDerivAt_Pser entire_cJ s
lemma hasDerivAt_PJ1 (s : ℝ) : HasDerivAt PJ1 (Pser (Dco (Dco cJ)) s) s :=
  hasDerivAt_Pser entire_cJ.dco s
lemma hasDerivAt_Qs (s : ℝ) : HasDerivAt Qs (Q1 s) s := hasDerivAt_Pser entire_cS.sh s
lemma hasDerivAt_Q1 (s : ℝ) : HasDerivAt Q1 (Pser (Dco (Dco (Sh cS))) s) s :=
  hasDerivAt_Pser entire_cS.sh.dco s

lemma Qs_eq (s : ℝ) : s * PS s = Qs s := mul_Pser entire_cS s

lemma diff_PJ1 : Differentiable ℝ PJ1 := fun s => (hasDerivAt_PJ1 s).differentiableAt
lemma diff_Q1 : Differentiable ℝ Q1 := fun s => (hasDerivAt_Q1 s).differentiableAt

/-- the real radial profiles -/
noncomputable def ell (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * Real.log t
noncomputable def ell1 (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * t⁻¹
noncomputable def Jt (A t : ℝ) : ℝ := PJ (A * t)
noncomputable def J1t (A t : ℝ) : ℝ := A * PJ1 (A * t)
noncomputable def Rt (A t : ℝ) : ℝ := Jt A t * ell t + -(1 / (2 * Real.pi)) * Qs (A * t)
noncomputable def R1t (A t : ℝ) : ℝ :=
  J1t A t * ell t + Jt A t * ell1 t + -(1 / (2 * Real.pi)) * (A * Q1 (A * t))

lemma hasDerivAt_ell (t : ℝ) (ht : t ≠ 0) : HasDerivAt ell (ell1 t) t :=
  (Real.hasDerivAt_log ht).const_mul _

lemma hasDerivAt_Jt (A t : ℝ) : HasDerivAt (Jt A) (J1t A t) t := by
  have := (hasDerivAt_PJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  exact this.congr_deriv (by simp only [J1t]; ring)

lemma hasDerivAt_Rt (A t : ℝ) (ht : t ≠ 0) : HasDerivAt (Rt A) (R1t A t) t := by
  have hQ := (hasDerivAt_Qs (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have := ((hasDerivAt_Jt A t).mul (hasDerivAt_ell t ht)).add (hQ.const_mul (-(1 / (2 * Real.pi))))
  exact this.congr_deriv (by simp only [R1t]; ring)

end

section

open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering

end

section

open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering

lemma R1t_diff (A t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (R1t A) t := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => A * t) t :=
    (differentiableAt_const A).mul differentiableAt_id
  have hP := (diff_PJ1 (A * t)).comp t hlin
  have hQ := (diff_Q1 (A * t)).comp t hlin
  have hl := (hasDerivAt_ell t ht.ne').differentiableAt
  have hJd := (hasDerivAt_Jt A t).differentiableAt
  have hl1 : DifferentiableAt ℝ ell1 t := (differentiableAt_const _).mul (differentiableAt_inv ht.ne')
  exact ((((differentiableAt_const A).mul hP).mul hl).add (hJd.mul hl1)).add
    ((differentiableAt_const _).mul ((differentiableAt_const A).mul hQ))

lemma J1t_diff (A t : ℝ) : DifferentiableAt ℝ (J1t A) t :=
  (differentiableAt_const A).mul ((diff_PJ1 (A * t)).comp t
    ((differentiableAt_const A).mul differentiableAt_id))

end

section

open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering

end

section

open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

noncomputable def Qp (k : ℝ) (t : ℝ) : ℂ :=
  (Rt (k ^ 2 / 4) t : ℂ) + (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (Jt (k ^ 2 / 4) t : ℂ)

noncomputable def Qp1 (k : ℝ) (t : ℝ) : ℂ :=
  (R1t (k ^ 2 / 4) t : ℂ) + (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (J1t (k ^ 2 / 4) t : ℂ)

lemma phi_eq_Qp (k : ℝ) (hk : 0 < k) (y z : R2) (hy : y ≠ z) :
    Phi k y z = Qp k (‖y - z‖ ^ 2) := by
  rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
  simp only [Qp, bF, Rt, Jt, ell]
  have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
  rw [htq, ← Qs_eq]
  push_cast
  ring

lemma hasDerivAt_Qp (k t : ℝ) (ht : t ≠ 0) : HasDerivAt (Qp k) (Qp1 k t) t := by
  have h := ((hasDerivAt_Rt (k ^ 2 / 4) t ht).ofReal_comp).add
    (((hasDerivAt_Jt (k ^ 2 / 4) t).ofReal_comp).const_mul (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)))
  exact h


/-- the kernel of the radiation condition, explicitly -/
lemma dPhi_dy2_eq (k : ℝ) (hk : 0 < k) (x : R2) (h t : ℝ) (hx : x 1 < h) :
    dPhi_dy2 k x (pt t h) = 2 * ((h - x 1 : ℝ) : ℂ) * Qp1 k ((x 0 - t) ^ 2 + (x 1 - h) ^ 2) := by
  unfold dPhi_dy2
  have hpt0 : (pt t h) 0 = t := by simp [pt]
  have hpt1 : (pt t h) 1 = h := by simp [pt]
  rw [hpt0, hpt1]
  set ρ : ℝ → ℝ := fun s => (x 0 - t) ^ 2 + (x 1 - s) ^ 2
  have hρ : ∀ s, ‖x - pt t s‖ ^ 2 = ρ s := fun s => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [pt, ρ, sq_abs]
  have hρpos : 0 < ρ h := by simp only [ρ]; nlinarith [sq_nonneg (x 0 - t), sq_pos_of_pos (sub_pos.mpr hx)]
  have hne : ∀ s, x 1 < s → x ≠ pt t s := fun s hs heq => by
    have := congrArg (fun y : R2 => y 1) heq
    simp [pt] at this; linarith
  have hev : (fun s => Phi k x (pt t s)) =ᶠ[𝓝 h] fun s => Qp k (ρ s) := by
    filter_upwards [lt_mem_nhds hx] with s hs
    rw [phi_eq_Qp k hk x (pt t s) (hne s hs), hρ]
  rw [hev.deriv_eq]
  have hρd : HasDerivAt ρ (2 * (h - x 1)) h := by
    have := ((hasDerivAt_const h (x 1)).sub (hasDerivAt_id h)).pow 2 |>.const_add ((x 0 - t) ^ 2)
    refine this.congr_deriv ?_
    simp; ring
  have hc := (hasDerivAt_Qp k (ρ h) hρpos.ne').scomp h hρd
  have e : (fun s => Qp k (ρ s)) = Qp k ∘ ρ := rfl
  rw [e, hc.deriv, Complex.real_smul]
  push_cast
  ring

lemma Qp1_bound (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ ρ : ℝ, 1 ≤ ρ → ‖Qp1 k ρ‖ ≤ C * ρ ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := phi_decay k hk
  refine ⟨C0 / 2, fun ρ hρ => ?_⟩
  set r := Real.sqrt ρ with hrdef
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr hρ
  have hr0 : 0 < r := by linarith
  have hrr : r ^ 2 = ρ := Real.sq_sqrt (by linarith)
  set y : R2 := EuclideanSpace.single 0 r
  have hy : ‖y - 0‖ = r := by
    rw [sub_zero, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos hr0]
  have hy0 : y ≠ 0 := fun h => by rw [h, sub_zero, norm_zero] at hy; linarith
  obtain ⟨-, hgrad⟩ := hC0 0 y (by rw [hy]; exact hr1)
  rw [hy] at hgrad
  -- the derivative in the radial direction
  have hloc : (fun y' => Phi k y' 0) =ᶠ[𝓝 y] fun y' => Qp k (‖y' - 0‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hy0] with w hw
    exact phi_eq_Qp k hk w 0 hw
  have hN : HasFDerivAt (fun y' : R2 => ‖y' - 0‖ ^ 2) (2 • innerSL ℝ (y - 0)) y :=
    (((hasFDerivAt_id y).sub_const 0).norm_sq).congr_fderiv (by ext v; simp)
  have hPx : HasDerivAt (Qp k) (Qp1 k (‖y - 0‖ ^ 2)) ((fun y' : R2 => ‖y' - 0‖ ^ 2) y) :=
    hasDerivAt_Qp k _ (by rw [hy]; positivity)
  have hF := hPx.hasFDerivAt.comp y hN
  have hF' : HasFDerivAt (fun y' => Qp k (‖y' - 0‖ ^ 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp1 k (‖y - 0‖ ^ 2))).comp
        (2 • innerSL ℝ (y - 0))) y := hF
  set u : R2 := r⁻¹ • (y - 0)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, hy, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]; field_simp
  have hval : fderiv ℝ (fun y' => Phi k y' 0) y u = ((2 * r : ℝ) : ℂ) * Qp1 k ρ := by
    rw [hloc.fderiv_eq, hF'.fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, u]
    rw [hy, hrr]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, hy, nsmul_eq_mul]
    rw [Complex.real_smul]
    congr 1
    push_cast
    field_simp
  have hle : ‖fderiv ℝ (fun y' => Phi k y' 0) y u‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hu, mul_one]; exact hgrad
  rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  have hr32 : r ^ (-(1 / 2 : ℝ)) / (2 * r) = ρ ^ (-(3 / 4 : ℝ)) / 2 := by
    rw [hrdef, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    have hρ0 : 0 < ρ := by linarith
    rw [show (1 / 2 : ℝ) * -(1 / 2) = -(3 / 4) + 1 / 2 by norm_num, Real.rpow_add hρ0]
    have : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ0 _
    field_simp
  have : ‖Qp1 k ρ‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc ‖Qp1 k ρ‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) / (2 * r) := this
    _ = C0 * (r ^ (-(1 / 2 : ℝ)) / (2 * r)) := by ring
    _ = C0 / 2 * ρ ^ (-(3 / 4 : ℝ)) := by rw [hr32]; ring

end

section

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering

end

section

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering

end

section

open MeasureTheory Filter Topology InnerProductSpace Set
open RoughSurfaceScattering

/-- `Φ` depends only on the distance -/
lemma phi_congr_norm (k : ℝ) (a b c d : R2) (h : ‖a - b‖ = ‖c - d‖) : Phi k a b = Phi k c d := by
  unfold Phi; rw [h]

lemma norm_two_coords (a b c d : R2) (h0 : (a - b) 0 ^ 2 = (c - d) 0 ^ 2)
    (h1 : (a - b) 1 ^ 2 = (c - d) 1 ^ 2) : ‖a - b‖ = ‖c - d‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  rw [h0, h1]

lemma dPhi_reflect (k : ℝ) (x : R2) (s h : ℝ) :
    dPhi_dy2 k (pt (x 0) (-(x 1))) (pt s (-h)) = -dPhi_dy2 k x (pt s h) := by
  unfold dPhi_dy2
  have e0 : (pt s (-h) : R2) 0 = s := by simp [pt]
  have e1 : (pt s (-h) : R2) 1 = -h := by simp [pt]
  have e0' : (pt s h : R2) 0 = s := by simp [pt]
  have e1' : (pt s h : R2) 1 = h := by simp [pt]
  rw [e0, e1, e0', e1']
  have hfun : (fun r => Phi k (pt (x 0) (-(x 1))) (pt s r)) = fun r => Phi k x (pt s (-r)) := by
    funext r; apply phi_congr_norm; apply norm_two_coords <;> simp [pt] <;> ring
  have hc := deriv_comp_neg (f := fun t => Phi k x (pt s t)) (x := -h)
  simp only [neg_neg] at hc
  rw [hfun, hc]

lemma Qp1_contOn (k : ℝ) : ContinuousOn (Qp1 k) (Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  refine ContinuousAt.continuousWithinAt ?_
  have h1 := (R1t_diff (k ^ 2 / 4) t ht0).continuousAt
  have h2 := (J1t_diff (k ^ 2 / 4) t).continuousAt
  exact (Complex.continuous_ofReal.continuousAt.comp h1).add
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2))

/-- the upward kernel, explicitly -/
lemma Kup_eq (k : ℝ) (hk : 0 < k) (y : R2) (t h0 : ℝ) (hy : h0 < y 1) :
    dPhi_dy2 k y (pt t h0) = -(2 * ((y 1 - h0 : ℝ) : ℂ) * Qp1 k ((y 0 - t) ^ 2 + (y 1 - h0) ^ 2)) := by
  have h1 := dPhi_reflect k y t h0
  have h2 := dPhi_dy2_eq k hk (pt (y 0) (-(y 1))) (-h0) t (by simp [pt]; linarith)
  rw [h1] at h2
  have e0 : (pt (y 0) (-(y 1)) : R2) 0 = y 0 := by simp [pt]
  have e1 : (pt (y 0) (-(y 1)) : R2) 1 = -(y 1) := by simp [pt]
  rw [e0, e1] at h2
  have : dPhi_dy2 k y (pt t h0) = -(2 * ((-h0 - -y 1 : ℝ) : ℂ) * Qp1 k ((y 0 - t) ^ 2 + (-y 1 - -h0) ^ 2)) := by
    linear_combination -h2
  rw [this]; congr 3
  · push_cast; ring
  · ring

lemma Qp1_integrable (k : ℝ) (hk : 0 < k) (d : ℝ) (hd : 0 < d) (c : ℝ) :
    Integrable (fun s : ℝ => Qp1 k ((c - s) ^ 2 + d ^ 2)) := by
  obtain ⟨C1, hC1⟩ := Qp1_bound k hk
  have hcont : Continuous (fun s : ℝ => Qp1 k ((c - s) ^ 2 + d ^ 2)) :=
    (Qp1_contOn k).comp_continuous (by fun_prop) (fun s => by
      show (0 : ℝ) < (c - s) ^ 2 + d ^ 2; positivity)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := c - 1) (b := c + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  have hg : Integrable (fun s : ℝ => (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (r := 3 / 2) (by simp; norm_num)).comp_sub_right c
  refine (hg.const_mul (|M0| * 4 + |C1| * 4)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun s => ?_)
  have hb0 : 0 < 1 + ‖s - c‖ := by positivity
  have hp : 0 < (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hb0 _
  by_cases hs : |s - c| ≤ 1
  · have hmem : s ∈ Icc (c - 1) (c + 1) := by
      rw [abs_le] at hs; exact ⟨by linarith, by linarith⟩
    have h1 := hM0 s hmem
    have h2 : (1 / 4 : ℝ) ≤ (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
      have hle : 1 + ‖s - c‖ ≤ 2 := by rw [Real.norm_eq_abs]; linarith
      have := Real.rpow_le_rpow_of_nonpos hb0 hle (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
      refine le_trans ?_ this
      rw [show (2 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (2 ^ (3 / 2 : ℝ)) by
        rw [Real.rpow_neg (by norm_num), one_div]]
      have : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    calc ‖Qp1 k ((c - s) ^ 2 + d ^ 2)‖ ≤ |M0| := h1.trans (le_abs_self _)
      _ ≤ |M0| * 4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by nlinarith [abs_nonneg M0]
      _ ≤ (|M0| * 4 + |C1| * 4) * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
          gcongr; linarith [abs_nonneg C1]
  · push_neg at hs
    have hρ : 1 ≤ (c - s) ^ 2 + d ^ 2 := by
      have : 1 ≤ (s - c) ^ 2 := by nlinarith [abs_nonneg (s - c), sq_abs (s - c)]
      nlinarith [sq_nonneg d]
    have h1 := hC1 _ hρ
    -- `ρ^{-3/4} ≤ |s-c|^{-3/2} ≤ 4 (1+|s-c|)^{-3/2}`
    have hsc : 0 < |s - c| := by linarith
    have hA : ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) ≤ |s - c| ^ (-(3 / 2 : ℝ)) := by
      have hle : |s - c| ^ 2 ≤ (c - s) ^ 2 + d ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg d]
      have := Real.rpow_le_rpow_of_nonpos (by positivity) hle (show -(3 / 4 : ℝ) ≤ 0 by norm_num)
      refine this.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hsc.le]; norm_num
    have hB : |s - c| ^ (-(3 / 2 : ℝ)) ≤ 4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
      have hle : 1 + ‖s - c‖ ≤ 2 * |s - c| := by rw [Real.norm_eq_abs]; linarith
      have := Real.rpow_le_rpow_of_nonpos hb0 hle (show -(3 / 2 : ℝ) ≤ 0 by norm_num)
      rw [Real.mul_rpow (by norm_num) hsc.le] at this
      have h2 : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * 4 ≥ 1 := by
        rw [Real.rpow_neg (by norm_num)]
        have : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
      have hq : 0 ≤ |s - c| ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg _) _
      nlinarith
    calc ‖Qp1 k ((c - s) ^ 2 + d ^ 2)‖ ≤ C1 * ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) := h1
      _ ≤ |C1| * (4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ))) := by
          have h0 : 0 ≤ ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) := Real.rpow_nonneg (by positivity) _
          calc C1 * ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ))
              ≤ |C1| * ((c - s) ^ 2 + d ^ 2) ^ (-(3 / 4 : ℝ)) := by gcongr; exact le_abs_self C1
            _ ≤ |C1| * (4 * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ))) := by gcongr; exact hA.trans hB
      _ ≤ (|M0| * 4 + |C1| * 4) * (1 + ‖s - c‖) ^ (-(3 / 2 : ℝ)) := by
          nlinarith [abs_nonneg M0, abs_nonneg C1]

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

/-- the reflection `(x₁, x₂) ↦ (x₁, -x₂)` -/
noncomputable def sig (x : R2) : R2 := pt (x 0) (-(x 1))

lemma sig_sig (x : R2) : sig (sig x) = x := by
  ext i; fin_cases i <;> simp [sig, pt]

lemma sig_pt (t h : ℝ) : sig (pt t h) = pt t (-h) := by simp [sig, pt]

lemma kernel_int_up (k : ℝ) (hk : 0 < k) (x : R2) (h : ℝ) (hx : h < x 1) :
    Integrable (fun t => dPhi_dy2 k x (pt t h)) := by
  have := (Qp1_integrable k hk (x 1 - h) (by linarith) (x 0)).const_mul (-(2 * ((x 1 - h : ℝ) : ℂ)))
  exact this.congr (Eventually.of_forall fun t => by simp only; rw [Kup_eq k hk x t h hx]; ring)

lemma cont_line (h : ℝ) : Continuous fun t : ℝ => (pt t h : R2) := by
  have : (fun t : ℝ => (pt t h : R2)) = fun t => t • pt 1 0 + h • pt 0 1 := by
    funext t; ext i; fin_cases i <;> simp [pt]
  rw [this]; fun_prop

end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

/-- comparing unit directions: `‖a/|a| - b/|b|‖ ≤ 2‖a - b‖/|a|` -/
lemma unit_diff_le (a b : R2) (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    simp only [smul_sub, sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hna]
  have h2 : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ = |‖b‖ - ‖a‖| / ‖a‖ := by
    rw [inv_sub_inv hna.ne' hnb.ne', abs_div, abs_mul, abs_of_pos hna, abs_of_pos hnb]
    field_simp
  rw [h2]
  have h3 : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
  rw [show 2 * ‖a - b‖ / ‖a‖ = ‖a‖⁻¹ * ‖a - b‖ + ‖a - b‖ / ‖a‖ by field_simp; ring]
  gcongr

/-- transfer of the Sommerfeld bound from the centre `p` to the centre `c` -/
lemma somm_transfer (k : ℝ) (f : R2 → ℂ) (p c y : R2) (R D A B : ℝ) (hR0 : 0 < R)
    (hR : ‖y - c‖ = R) (hyp : y ≠ p) (hD : ‖p - c‖ ≤ D) (hA : ‖fderiv ℝ f y‖ ≤ A)
    (hB : ‖fderiv ℝ f y (‖y - p‖⁻¹ • (y - p)) - Complex.I * k * f y‖ ≤ B) :
    ‖fderiv ℝ f y (R⁻¹ • (y - c)) - Complex.I * k * f y‖ ≤ B + A * (2 * D / R) := by
  have hyc : y - c ≠ 0 := fun h0 => by rw [h0, norm_zero] at hR; linarith
  have hyp' : y - p ≠ 0 := sub_ne_zero.mpr hyp
  set uc := R⁻¹ • (y - c)
  set up := ‖y - p‖⁻¹ • (y - p)
  have hdiff : ‖uc - up‖ ≤ 2 * D / R := by
    have := unit_diff_le (y - c) (y - p) hyc hyp'
    rw [hR, show (y - c) - (y - p) = p - c by abel] at this
    exact this.trans (by gcongr)
  have e : fderiv ℝ f y uc - Complex.I * k * f y =
      (fderiv ℝ f y up - Complex.I * k * f y) + fderiv ℝ f y (uc - up) := by
    rw [map_sub]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add hB ?_)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  exact mul_le_mul hA hdiff (norm_nonneg _) hA0

end

section

open MeasureTheory Complex
open scoped ContDiff
open RoughSurfaceScattering

namespace GCD

/-- weight `w(t) = t^{-1/2} / (t - 2i)^{1/2}` -/
noncomputable def w (t : ℝ) : ℂ :=
  ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / (((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ))

noncomputable def F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (t : ℝ) : ℂ :=
  w t * ((t ^ n : ℝ) : ℂ) * ((Real.exp (-k * q.1 * t) : ℝ) : ℂ) * (((t : ℂ) - I * q.2)⁻¹) ^ m

noncomputable def L (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) : ℂ := ∫ t in Set.Ioi (0 : ℝ), F k n m q t

lemma ne_two (t : ℝ) : (t : ℂ) - 2 * I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this

lemma norm_w_le (t : ℝ) (ht : 0 < t) : ‖w t‖ ≤ t ^ (-(1 / 2 : ℝ)) := by
  unfold w
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _),
    norm_cpow_of_ne_zero (ne_two t)]
  have him : ((1 / 2 : ℂ)).im = 0 := by norm_num
  have hre : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [him, hre, mul_zero, Real.exp_zero, div_one]
  have h2 : (2 : ℝ) ≤ ‖(t : ℂ) - 2 * I‖ := by
    have := Complex.abs_im_le_norm ((t : ℂ) - 2 * I)
    simpa using this
  have h1 : (1 : ℝ) ≤ ‖(t : ℂ) - 2 * I‖ ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  rw [div_le_iff₀ (by linarith)]
  have hp : 0 < t ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ht _
  nlinarith

lemma ne_a (t a : ℝ) (ha : 0 < a) : (t : ℂ) - I * a ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

lemma norm_inv_le (t a : ℝ) (ha : 0 < a) : ‖((t : ℂ) - I * a)⁻¹‖ ≤ a⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ ha
  have := Complex.abs_im_le_norm ((t : ℂ) - I * a)
  simp at this
  rw [abs_of_pos ha] at this
  exact this

lemma norm_F_le (k : ℝ) (hk : 0 < k) (n m : ℕ) (q : ℝ × ℝ) (r1 a1 : ℝ) (ha1 : 0 < a1)
    (hq1 : r1 ≤ q.1) (hq2 : a1 ≤ q.2) (t : ℝ) (ht : 0 < t) :
    ‖F k n m q t‖ ≤ a1⁻¹ ^ m * (t ^ ((n : ℝ) - 1 / 2) * Real.exp (-(k * r1) * t)) := by
  unfold F
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos ht n), abs_of_pos (Real.exp_pos _)]
  have hw := norm_w_le t ht
  have hi : ‖((t : ℂ) - I * q.2)⁻¹‖ ^ m ≤ a1⁻¹ ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) ((norm_inv_le t q.2 (by linarith)).trans
      (inv_anti₀ ha1 hq2)) m
  have he : Real.exp (-k * q.1 * t) ≤ Real.exp (-(k * r1) * t) := by
    apply Real.exp_le_exp.2
    have : k * r1 * t ≤ k * q.1 * t := by
      apply mul_le_mul_of_nonneg_right _ ht.le
      exact mul_le_mul_of_nonneg_left hq1 hk.le
    linarith
  have hpow : t ^ ((n : ℝ) - 1 / 2) = t ^ (-(1 / 2 : ℝ)) * t ^ n := by
    rw [show (n : ℝ) - 1 / 2 = -(1 / 2) + n by ring, Real.rpow_add ht, Real.rpow_natCast]
  rw [hpow]
  have h0 : 0 ≤ ‖w t‖ := norm_nonneg _
  have h3 : 0 ≤ ‖((t : ℂ) - I * q.2)⁻¹‖ ^ m := by positivity
  have h4 : 0 ≤ t ^ n := by positivity
  calc ‖w t‖ * t ^ n * Real.exp (-k * q.1 * t) * ‖((t : ℂ) - I * q.2)⁻¹‖ ^ m
      ≤ t ^ (-(1 / 2 : ℝ)) * t ^ n * Real.exp (-(k * r1) * t) * a1⁻¹ ^ m := by
        gcongr
    _ = _ := by ring


/-- the `q`-derivative of the integrand -/
noncomputable def F' (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-(k : ℂ) * F k (n + 1) m q t) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * m * F k n (m + 1) q t)

lemma hasDerivAt_exp_part (k t s : ℝ) :
    HasDerivAt (fun s : ℝ => ((Real.exp (-k * s * t) : ℝ) : ℂ))
      (((Real.exp (-k * s * t) : ℝ) : ℂ) * ((-k * t : ℝ) : ℂ)) s := by
  have h : HasDerivAt (fun s : ℝ => Real.exp (-k * s * t)) (Real.exp (-k * s * t) * (-k * t)) s := by
    have := (((hasDerivAt_id' s).const_mul (-k)).mul_const t).exp
    simpa using this
  have := h.ofReal_comp
  simpa using this

lemma hasDerivAt_inv_part (t s : ℝ) (hs : 0 < s) (m : ℕ) :
    HasDerivAt (fun s : ℝ => (((t : ℂ) - I * s)⁻¹) ^ m)
      (I * m * (((t : ℂ) - I * s)⁻¹) ^ (m + 1)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (t : ℂ) - I * s) (-I) s := by
    have := ((hasDerivAt_id s).ofReal_comp).const_mul I
    simpa using this.const_sub (t : ℂ)
  have hne := ne_a t s hs
  have h2 : HasDerivAt (fun s : ℝ => ((t : ℂ) - I * s)⁻¹) (- -I / ((t : ℂ) - I * s) ^ 2) s :=
    h1.inv hne
  have h3 : HasDerivAt (fun s : ℝ => (((t : ℂ) - I * s)⁻¹) ^ m)
      (m * (((t : ℂ) - I * s)⁻¹) ^ (m - 1) * (- -I / ((t : ℂ) - I * s) ^ 2)) s := h2.pow m
  convert h3 using 1
  rcases m with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    rw [div_eq_mul_inv, ← inv_pow]
    push_cast
    ring

lemma hasFDerivAt_F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (hq : 0 < q.2) (t : ℝ) (ht : 0 < t) :
    HasFDerivAt (fun q => F k n m q t) (F' k n m q t) q := by
  set c : ℂ := w t * ((t ^ n : ℝ) : ℂ) with hc
  have he : HasFDerivAt (fun q : ℝ × ℝ => ((Real.exp (-k * q.1 * t) : ℝ) : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        (((Real.exp (-k * q.1 * t) : ℝ) : ℂ) * ((-k * t : ℝ) : ℂ))) q := by
    have := (hasDerivAt_exp_part k t q.1).hasFDerivAt.comp q (hasFDerivAt_fst (p := q))
    exact this.congr_fderiv (by ext <;> simp)
  have hi : HasFDerivAt (fun q : ℝ × ℝ => (((t : ℂ) - I * q.2)⁻¹) ^ m)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (I * m * (((t : ℂ) - I * q.2)⁻¹) ^ (m + 1))) q := by
    have := (hasDerivAt_inv_part t q.2 hq m).hasFDerivAt.comp q (hasFDerivAt_snd (p := q))
    exact this.congr_fderiv (by ext <;> simp)
  have hprod := (he.const_mul c).mul hi
  unfold F'
  refine hprod.congr_fderiv ?_
  ext
  · simp [F, hc]; push_cast; ring
  · simp [F, hc]; push_cast; ring


lemma continuousOn_w : ContinuousOn w (Set.Ioi 0) := by
  intro t ht
  have ht' : (0 : ℝ) < t := ht
  apply ContinuousAt.continuousWithinAt
  unfold w
  have h1 : ContinuousAt (fun t : ℝ => ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const t _ (Or.inl ht'.ne'))
  have hsl : ((t : ℂ) - 2 * I) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; right; simp
  have h2 : ContinuousAt (fun t : ℝ => ((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ)) t :=
    (continuousAt_cpow_const hsl).comp (f := fun t : ℝ => (t : ℂ) - 2 * I) (by fun_prop)
  have h3 : ((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => ne_two t h.1
  exact h1.div h2 h3

lemma continuousOn_F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (hq : 0 < q.2) :
    ContinuousOn (F k n m q) (Set.Ioi 0) := by
  unfold F
  refine ((continuousOn_w.mul ?_).mul ?_).mul ?_
  · exact (Complex.continuous_ofReal.comp (continuous_pow n)).continuousOn
  · exact (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t : ℝ =>
      Real.exp (-k * q.1 * t))).continuousOn
  · refine ContinuousOn.pow ?_ m
    refine ContinuousOn.inv₀ (by fun_prop) fun t _ => ne_a t q.2 hq

lemma aesm_F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (hq : 0 < q.2) :
    AEStronglyMeasurable (F k n m q) (volume.restrict (Set.Ioi 0)) :=
  (continuousOn_F k n m q hq).aestronglyMeasurable measurableSet_Ioi

lemma integrable_bound (n : ℕ) (b : ℝ) (hb : 0 < b) (c : ℝ) :
    Integrable (fun t : ℝ => c * (t ^ ((n : ℝ) - 1 / 2) * Real.exp (-b * t)))
      (volume.restrict (Set.Ioi 0)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ) - 1 / 2) (b := b)
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) one_pos hb
  refine Integrable.const_mul ?_ c
  refine h.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp [Real.rpow_one]

lemma integrable_F (k : ℝ) (hk : 0 < k) (n m : ℕ) (q : ℝ × ℝ) (hq1 : 0 < q.1) (hq2 : 0 < q.2) :
    Integrable (F k n m q) (volume.restrict (Set.Ioi 0)) := by
  refine Integrable.mono' (integrable_bound n (k * q.1) (by positivity) (q.2⁻¹ ^ m))
    (aesm_F k n m q hq2) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have := norm_F_le k hk n m q q.1 q.2 hq2 le_rfl le_rfl t ht
  simpa [neg_mul] using this

lemma norm_smulRight_fst (c : ℂ) : ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight c‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', norm_smul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)

lemma norm_smulRight_snd (c : ℂ) : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight c‖ ≤ ‖c‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', norm_smul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _)


noncomputable def D (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-(k : ℂ) * L k (n + 1) m q) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * m * L k n (m + 1) q)

lemma continuous_fst_smulRight :
    Continuous fun c : ℂ => (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight c :=
  (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous

lemma continuous_snd_smulRight :
    Continuous fun c : ℂ => (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight c :=
  (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)).continuous

lemma hasFDerivAt_L (k : ℝ) (hk : 0 < k) (n m : ℕ) (q0 : ℝ × ℝ) (h1 : 0 < q0.1) (h2 : 0 < q0.2) :
    HasFDerivAt (L k n m) (D k n m q0) q0 := by
  set δ := min q0.1 q0.2 / 2 with hδ
  have hδpos : 0 < δ := by positivity
  set r1 := q0.1 / 2
  set a1 := q0.2 / 2
  have ha1 : 0 < a1 := by positivity
  have hball : ∀ q ∈ Metric.ball q0 δ, r1 ≤ q.1 ∧ a1 ≤ q.2 := by
    intro q hq
    rw [Metric.mem_ball, dist_eq_norm] at hq
    have e1 := norm_fst_le (q - q0)
    have e2 := norm_snd_le (q - q0)
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at e1 e2
    have m1 : min q0.1 q0.2 ≤ q0.1 := min_le_left _ _
    have m2 : min q0.1 q0.2 ≤ q0.2 := min_le_right _ _
    constructor
    · have := neg_abs_le (q.1 - q0.1); simp only [r1]; linarith
    · have := neg_abs_le (q.2 - q0.2); simp only [a1]; linarith
  set bound : ℝ → ℝ := fun t =>
    k * (a1⁻¹ ^ m * (t ^ (((n + 1 : ℕ) : ℝ) - 1 / 2) * Real.exp (-(k * r1) * t))) +
      m * (a1⁻¹ ^ (m + 1) * (t ^ ((n : ℝ) - 1 / 2) * Real.exp (-(k * r1) * t))) with hbound
  have hbi : Integrable bound (volume.restrict (Set.Ioi 0)) := by
    have hb : 0 < k * r1 := by positivity
    have i1 := integrable_bound (n + 1) (k * r1) hb (k * a1⁻¹ ^ m)
    have i2 := integrable_bound n (k * r1) hb (m * a1⁻¹ ^ (m + 1))
    refine (i1.add i2).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [hbound, Pi.add_apply, neg_mul]; ring
  have hmeasF' : AEStronglyMeasurable (F' k n m q0) (volume.restrict (Set.Ioi 0)) := by
    unfold F'
    exact (continuous_fst_smulRight.comp_aestronglyMeasurable
      ((aesm_F k (n + 1) m q0 h2).const_mul _)).add
      (continuous_snd_smulRight.comp_aestronglyMeasurable
      ((aesm_F k n (m + 1) q0 h2).const_mul _))
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (μ := volume.restrict (Set.Ioi 0)) (F := fun q t => F k n m q t) (F' := fun q t => F' k n m q t)
    (bound := bound) (Metric.ball_mem_nhds q0 hδpos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds q0 hδpos) fun q hq =>
      aesm_F k n m q (lt_of_lt_of_le ha1 (hball q hq).2))
    (integrable_F k hk n m q0 h1 h2) hmeasF' ?_ hbi ?_
  · -- identify the derivative
    have hA : Integrable (fun t => -(k : ℂ) * F k (n + 1) m q0 t) (volume.restrict (Set.Ioi 0)) :=
      (integrable_F k hk (n + 1) m q0 h1 h2).const_mul _
    have hB : Integrable (fun t => I * m * F k n (m + 1) q0 t) (volume.restrict (Set.Ioi 0)) :=
      (integrable_F k hk n (m + 1) q0 h1 h2).const_mul _
    have hint1 : Integrable (F' k n m q0) (volume.restrict (Set.Ioi 0)) := by
      have i1 := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).integrable_comp hA
      have i2 := (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).integrable_comp hB
      exact (i1.add i2).congr (Filter.Eventually.of_forall fun t => by simp [F'])
    have heq : ∫ t, F' k n m q0 t ∂(volume.restrict (Set.Ioi 0)) = D k n m q0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      rw [ContinuousLinearMap.integral_apply hint1]
      simp only [F', D, L, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      have hA' : Integrable (fun t => v.1 • (-(k : ℂ) * F k (n + 1) m q0 t))
          (volume.restrict (Set.Ioi 0)) := hA.smul v.1
      have hB' : Integrable (fun t => v.2 • (I * m * F k n (m + 1) q0 t))
          (volume.restrict (Set.Ioi 0)) := hB.smul v.2
      rw [integral_add hA' hB', integral_smul, integral_smul,
        integral_const_mul, integral_const_mul]
    rw [← heq]
    exact key
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht q hq => ?_)
    have ht' : (0 : ℝ) < t := ht
    obtain ⟨hq1, hq2⟩ := hball q hq
    have b1 := norm_F_le k hk (n + 1) m q r1 a1 ha1 hq1 hq2 t ht'
    have b2 := norm_F_le k hk n (m + 1) q r1 a1 ha1 hq1 hq2 t ht'
    unfold F'
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_smulRight_fst _).trans ?_) ((norm_smulRight_snd _).trans ?_)
    · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
      exact mul_le_mul_of_nonneg_left b1 hk.le
    · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg m)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht q hq => ?_)
    exact hasFDerivAt_F k n m q (lt_of_lt_of_le ha1 (hball q hq).2) t ht


def Ω : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2}

lemma isOpen_Ω : IsOpen Ω :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

lemma contDiffOn_L (k : ℝ) (hk : 0 < k) (N : ℕ) :
    ∀ n m : ℕ, ContDiffOn ℝ N (L k n m) Ω := by
  induction N with
  | zero =>
    intro n m
    rw [Nat.cast_zero, contDiffOn_zero]
    intro q hq
    exact (hasFDerivAt_L k hk n m q hq.1 hq.2).continuousAt.continuousWithinAt
  | succ N ih =>
    intro n m
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_Ω]
    refine ⟨fun q hq => (hasFDerivAt_L k hk n m q hq.1 hq.2).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    have hD : ContDiffOn ℝ N (D k n m) Ω := by
      unfold D
      refine ContDiffOn.add ?_ ?_
      · exact (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn
          (contDiffOn_const.mul (ih (n + 1) m))
      · exact (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn
          (contDiffOn_const.mul (ih n (m + 1)))
    exact hD.congr fun q hq => (hasFDerivAt_L k hk n m q hq.1 hq.2).fderiv


lemma integrand_eq (k : ℝ) (z : R2) (hr : 0 < ‖z‖) (ha : 0 < ‖z‖ + z 1) (t : ℝ) :
    ((t ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖z‖ * t) : ℝ) : ℂ) *
        ((‖z‖ : ℂ) + (1 : ℝ) * z 1 * (1 + I * t)) /
        ((((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ)) *
          ((‖z‖ : ℂ) * t - I * (‖z‖ + (1 : ℝ) * z 1)) ^ 2) =
      (‖z‖ : ℂ)⁻¹ * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * F k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) t +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * F k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) t) := by
  have hapos : 0 < (‖z‖ + z 1) / ‖z‖ := div_pos ha hr
  have h1 := ne_a t _ hapos
  have h2 : ((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => ne_two t h.1
  have hr' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h3 : (‖z‖ : ℂ) * t - I * (‖z‖ + (1 : ℝ) * z 1) =
      (‖z‖ : ℂ) * ((t : ℂ) - I * (((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ)) := by
    push_cast; field_simp
  rw [h3]
  unfold F w
  push_cast
  field_simp
  ring


lemma Pimp_eq (k : ℝ) (hk : 0 < k) (z : R2) (hr : 0 < ‖z‖) (ha : 0 < ‖z‖ + z 1) :
    Pimp k 1 z = Complex.exp (I * k * ‖z‖) / Real.pi *
      ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖)) := by
  set q : ℝ × ℝ := (‖z‖, (‖z‖ + z 1) / ‖z‖) with hq
  have hq1 : 0 < q.1 := hr
  have hq2 : 0 < q.2 := div_pos ha hr
  have i0 := integrable_F k hk 0 2 q hq1 hq2
  have i1 := integrable_F k hk 1 2 q hq1 hq2
  unfold Pimp
  have hint : (∫ t in Set.Ioi (0 : ℝ),
      ((t ^ (-(1 / 2 : ℝ)) * Real.exp (-k * ‖z‖ * t) : ℝ) : ℂ) *
        ((‖z‖ : ℂ) + (1 : ℝ) * z 1 * (1 + I * t)) /
        ((((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ)) *
          ((‖z‖ : ℂ) * t - I * (‖z‖ + (1 : ℝ) * z 1)) ^ 2)) =
      (‖z‖ : ℂ)⁻¹ * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 q +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 q) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun t => integrand_eq k z hr ha t)]
    rw [integral_const_mul, integral_add (i0.const_mul _) (i1.const_mul _),
      integral_const_mul, integral_const_mul]
    rfl
  have hr' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  convert congrArg (fun X => (‖z‖ : ℂ) * Complex.exp (I * k * ‖z‖) / Real.pi * X) hint using 1
  field_simp


lemma contDiffAt_Pimp (k : ℝ) (hk : 0 < k) (z0 : R2) (hz : 0 < z0 1) :
    ContDiffAt ℝ ∞ (Pimp k 1) z0 := by
  have hle : |z0 1| ≤ ‖z0‖ := by
    have := EuclideanSpace.norm_eq z0
    rw [this, Fin.sum_univ_two]
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z0 0)]
  have hr0 : 0 < ‖z0‖ := lt_of_lt_of_le (abs_pos.2 hz.ne') hle
  have hz0 : z0 ≠ 0 := norm_pos_iff.1 hr0
  have hc1 : Continuous fun z : R2 => z 1 := by fun_prop
  set V : Set R2 := {z | 0 < ‖z‖ ∧ 0 < ‖z‖ + z 1}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_const (continuous_norm.add hc1))
  have hz0V : z0 ∈ V := ⟨hr0, by linarith⟩
  have hn : ContDiffAt ℝ ∞ (fun z : R2 => ‖z‖) z0 := contDiffAt_norm ℝ hz0
  have hc : ContDiffAt ℝ ∞ (fun z : R2 => z 1) z0 := by
    have : ContDiff ℝ ∞ (fun z : R2 => z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    exact this.contDiffAt
  have ha : ContDiffAt ℝ ∞ (fun z : R2 => (‖z‖ + z 1) / ‖z‖) z0 :=
    (hn.add hc).div hn hr0.ne'
  have hq : ContDiffAt ℝ ∞ (fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := hn.prodMk ha
  have hqΩ : (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) ∈ Ω := ⟨hr0, div_pos (by linarith) hr0⟩
  have hL : ∀ n m : ℕ, ContDiffAt ℝ ∞ (fun z : R2 => L k n m (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 := by
    intro n m
    have h : ContDiffOn ℝ ∞ (L k n m) Ω := contDiffOn_infty.2 fun N => contDiffOn_L k hk N n m
    have h' : ContDiffAt ℝ ∞ (L k n m) (‖z0‖, (‖z0‖ + z0 1) / ‖z0‖) :=
      h.contDiffAt (isOpen_Ω.mem_nhds hqΩ)
    exact ContDiffAt.comp (g := L k n m) (f := fun z : R2 => (‖z‖, (‖z‖ + z 1) / ‖z‖)) z0 h' hq
  have hof : ∀ g : R2 → ℝ, ContDiffAt ℝ ∞ g z0 → ContDiffAt ℝ ∞ (fun z => ((g z : ℝ) : ℂ)) z0 :=
    fun g hg => Complex.ofRealCLM.contDiff.contDiffAt.comp z0 hg
  have hexp : ContDiffAt ℝ ∞ (fun z : R2 => Complex.exp (I * k * ‖z‖)) z0 := by
    have h1 : ContDiffAt ℝ ∞ (fun z : R2 => I * (k : ℂ) * ((‖z‖ : ℝ) : ℂ)) z0 :=
      contDiffAt_const.mul (hof _ hn)
    exact h1.cexp
  have hH : ContDiffAt ℝ ∞ (fun z : R2 => Complex.exp (I * k * ‖z‖) / Real.pi *
      ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) * L k 0 2 (‖z‖, (‖z‖ + z 1) / ‖z‖) +
        I * ((((‖z‖ + z 1) / ‖z‖ : ℝ) : ℂ) - 1) * L k 1 2 (‖z‖, (‖z‖ + z 1) / ‖z‖))) z0 :=
    (hexp.div_const _).mul (((hof _ ha).mul (hL 0 2)).add
      ((contDiffAt_const.mul ((hof _ ha).sub contDiffAt_const)).mul (hL 1 2)))
  refine hH.congr_of_eventuallyEq ?_
  filter_upwards [hV.mem_nhds hz0V] with z hzV
  exact Pimp_eq k hk z hzV.1 hzV.2

lemma harmonic_le_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

lemma harmonic_nonneg' (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact Finset.sum_nonneg fun i _ => by positivity

/-- Coefficients of `J₀(x) = P_J((x/2)²)`. -/
noncomputable def cJ (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((m.factorial : ℝ) ^ 2)

/-- Coefficients of the series part of `Y₀`: `∑ (-1)^m H_{m+1} (x/2)^{2(m+1)}/((m+1)!)² =
t · P_S(t)` with `t = (x/2)²`. -/
noncomputable def cS (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (harmonic (m + 1) : ℝ) / (((m + 1).factorial : ℝ) ^ 2)

noncomputable def PJ (t : ℝ) : ℝ := ∑' m, cJ m * t ^ m
noncomputable def PS (t : ℝ) : ℝ := ∑' m, cS m * t ^ m

lemma fact_sq_ge (m : ℕ) : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  nlinarith

lemma besselJ0_eq (x : ℝ) : besselJ0 x = PJ ((x / 2) ^ 2) := by
  unfold besselJ0 PJ cJ
  congr 1; funext m
  rw [← pow_mul]; ring

lemma besselY0_eq (x : ℝ) :
    besselY0 x = 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
      PJ ((x / 2) ^ 2) + 2 / Real.pi * ((x / 2) ^ 2 * PS ((x / 2) ^ 2)) := by
  unfold besselY0
  rw [besselJ0_eq]
  congr 2
  unfold PS cS
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [← pow_mul, pow_succ]; ring

/-- `t = (k|y|/2)²`. -/
noncomputable def tq (k : ℝ) (y : R2) : ℝ := (k * ‖y‖ / 2) ^ 2

/-- Smooth factor in front of the logarithmic singularity: `a(y) = J₀(k|y|)`. -/
noncomputable def aF (k : ℝ) (y : R2) : ℂ := (PJ (tq k y) : ℂ)

/-- Smooth remainder `b(y)` of `Φ_k`. -/
noncomputable def bF (k : ℝ) (y : R2) : ℂ :=
  (Complex.I / 4 - (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (PJ (tq k y) : ℂ) - (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)

/-- `Φ_k(x,z) = a(x-z) Φ₀(x,z) + b(x-z)` away from the source point. -/
lemma phi_decomp (k : ℝ) (hk : 0 < k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bF k (x - z) := by
  have hr : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hlog : Real.log (k * ‖x - z‖ / 2) = Real.log ‖x - z‖ + Real.log (k / 2) := by
    rw [show k * ‖x - z‖ / 2 = ‖x - z‖ * (k / 2) by ring,
      Real.log_mul hr.ne' (by positivity)]
  have hlog2 : Real.log (1 / ‖x - z‖) = -Real.log ‖x - z‖ := by rw [one_div, Real.log_inv]
  simp only [Phi, hk.ne', if_false, if_true, hankel01, aF, bF, tq]
  rw [besselJ0_eq, besselY0_eq, hlog, hlog2]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


end GCD


open GCD in
end

section

open MeasureTheory Filter Topology Complex
open RoughSurfaceScattering

noncomputable section
namespace GS

def sLE : R2 ≃ₗ[ℝ] R2 where
  toFun := sig
  invFun := sig
  map_add' x y := by ext i; fin_cases i <;> simp [sig, pt] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [sig, pt]
  left_inv x := sig_sig x
  right_inv x := sig_sig x

lemma norm_sig (x : R2) : ‖sig x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [sig, pt]

def sI : R2 ≃ₗᵢ[ℝ] R2 := { sLE with norm_map' := norm_sig }

lemma sI_apply (x : R2) : sI x = sig x := rfl

lemma sig_sub (x y : R2) : sig x - sig y = sig (x - y) := by
  rw [← sI_apply, ← sI_apply, ← sI_apply, map_sub]

lemma sig_smul (c : ℝ) (x : R2) : c • sig x = sig (c • x) := by
  rw [← sI_apply, ← sI_apply, map_smul]

lemma lap_sig (f : R2 → ℂ) (x : R2) :
    Laplacian.laplacian (fun x => f (sig x)) x = Laplacian.laplacian f (sig x) := by
  let v := stdOrthonormalBasis ℝ R2
  have h1 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (f := fun x => f (sig x)) v) x
  have h2 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (f := f) (v.map sI))
    (sig x)
  rw [h1, h2]
  have e := (sI.toContinuousLinearEquiv).iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (Set.mem_univ (sI x)) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at e
  have e' : iteratedFDeriv ℝ 2 (fun x => f (sig x)) x =
      (iteratedFDeriv ℝ 2 f (sig x)).compContinuousLinearMap fun _ => (sI.toContinuousLinearEquiv : R2 →L[ℝ] R2) := e
  rw [e']
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
  congr 1
  ext j; fin_cases j <;> rfl

lemma fderiv_sig (f : R2 → ℂ) (x : R2) (hf : DifferentiableAt ℝ f (sig x)) :
    fderiv ℝ (fun x => f (sig x)) x = (fderiv ℝ f (sig x)).comp
      (sI.toContinuousLinearEquiv : R2 →L[ℝ] R2) := by
  have := hf.hasFDerivAt.comp x (sI.toContinuousLinearEquiv : R2 →L[ℝ] R2).hasFDerivAt
  exact this.fderiv

/-- clean far-field bounds for `Pimp` -/
theorem P_far (k : ℝ) (hk : 0 < k) : ∃ C : ℝ, ∀ w : R2, 0 < w 1 → 1 ≤ ‖w‖ →
    ‖Pimp k 1 w‖ ≤ C * ‖w‖ ^ (-(1 / 2 : ℝ)) ∧ ‖fderiv ℝ (Pimp k 1) w‖ ≤ C * ‖w‖ ^ (-(1 / 2 : ℝ)) ∧
    ‖fderiv ℝ (Pimp k 1) w (‖w‖⁻¹ • w) - I * k * Pimp k 1 w‖ ≤ C * ‖w‖ ^ (-(3 / 2 : ℝ)) := by
  set K1 := k ^ (-(1 / 2 : ℝ))
  set K3 := k ^ (-(3 / 2 : ℝ))
  set sp := Real.sqrt Real.pi
  have hpi := Real.pi_pos
  have hK1 : 0 ≤ K1 := by positivity
  have hK3 : 0 ≤ K3 := by positivity
  have hsp : 0 ≤ sp := Real.sqrt_nonneg _
  set c1 := 1 / Real.pi * (15 * sp * K1)
  set c2 := 1 / Real.pi * ((15 * K3 * (sp / 2) + 75 * K1 * sp) * (k + 2)) + 15 * sp * K1 * (k / Real.pi)
  set c3 := 1 / Real.pi * k * (15 * K3 * (sp / 2))
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := by positivity
  refine ⟨c1 + c2 + c3, fun w hw hr1 => ?_⟩
  obtain ⟨b1, b2, b3⟩ := PL.P_far_rho k hk w hw hr1
  have hr : 0 < ‖w‖ := by linarith
  set s := ‖w‖ ^ (-(1 / 2 : ℝ))
  set q := ‖w‖ ^ (-(3 / 2 : ℝ))
  have hs : 0 ≤ s := by positivity
  have hq : q ≤ s := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
  have A1 : (k * ‖w‖) ^ (-(1 / 2 : ℝ)) = K1 * s := Real.mul_rpow hk.le hr.le
  have A3 : (k * ‖w‖) ^ (-(3 / 2 : ℝ)) = K3 * q := Real.mul_rpow hk.le hr.le
  rw [A1] at b1 b2
  rw [A3] at b2 b3
  refine ⟨?_, ?_, ?_⟩
  · refine b1.trans ?_
    have : 1 / Real.pi * (15 * sp * (K1 * s)) = c1 * s := by ring
    rw [this]; gcongr; linarith
  · refine b2.trans ?_
    have e : c2 * s - (1 / Real.pi * ((15 * (K3 * q * (sp / 2)) + 75 * (K1 * s * sp)) * (k + 2)) +
        15 * sp * (K1 * s) * (k / Real.pi)) = 1 / Real.pi * (15 * K3 * (sp / 2)) * (k + 2) * (s - q) := by
      ring
    have : 0 ≤ 1 / Real.pi * (15 * K3 * (sp / 2)) * (k + 2) * (s - q) := by
      have : 0 ≤ s - q := by linarith
      positivity
    have : c2 * s ≤ (c1 + c2 + c3) * s := by gcongr; linarith
    linarith
  · refine b3.trans ?_
    have : 1 / Real.pi * k * (15 * (K3 * q * (sp / 2))) = c3 * q := by ring
    rw [this]; gcongr; linarith

end GS

end

section

open MeasureTheory Filter Topology Complex
open RoughSurfaceScattering

noncomputable section
namespace GS

lemma refl_ge (a : ℝ) (x y : R2) (hy : a < y 1) (hx : y 1 ≤ x 1) :
    ‖x - y‖ ≤ ‖x - refl a y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  apply Real.sqrt_le_sqrt
  simp [RoughSurfaceScattering.refl, pt]
  nlinarith

lemma phi_diff (k : ℝ) (hk : 0 < k) (z x : R2) (hx : x ≠ z) :
    DifferentiableAt ℝ (fun x' => Phi k x' z) x := by
  have h := phi_contDiffOn k hk z
  have ho : IsOpen {x : R2 | x ≠ z} := isOpen_ne
  exact (h.contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)

theorem G_somm (k : ℝ) (hk : 0 < k) (a : ℝ) (y : R2) (hay : a < y 1) (H : ℝ) (hyH : y 1 < H) :
    ∃ C : ℝ, ∀ x : R2, H ≤ x 1 → 1 ≤ ‖x - y‖ →
      ‖Gimp k a 1 x y‖ ≤ C * ‖x - y‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => Gimp k a 1 x' y) x‖ ≤ C * ‖x - y‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun x' => Gimp k a 1 x' y) x (‖x - y‖⁻¹ • (x - y)) - I * k * Gimp k a 1 x y‖ ≤
        C * ‖x - y‖ ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := phi_decay k hk
  obtain ⟨C1, hC1⟩ := phi_sommerfeld k hk
  obtain ⟨Cp, hCp⟩ := P_far k hk
  set y' := refl a y with hy'
  set D := ‖y' - y‖
  have hD : 0 ≤ D := norm_nonneg _
  set C := 3 * (|C0| + |C1| + |Cp|) * (1 + 2 * D)
  refine ⟨C, fun x hx hr1 => ?_⟩
  set r := ‖x - y‖ with hrdef
  have hr : 0 < r := by linarith
  have hrr : r ≤ ‖x - y'‖ := refl_ge a x y hay (by linarith)
  set r' := ‖x - y'‖
  have hr1' : 1 ≤ r' := le_trans hr1 hrr
  set s := r ^ (-(1 / 2 : ℝ))
  set q := r ^ (-(3 / 2 : ℝ))
  have hs : 0 ≤ s := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hss : r' ^ (-(1 / 2 : ℝ)) ≤ s := Real.rpow_le_rpow_of_nonpos hr hrr (by norm_num)
  have hqq : r' ^ (-(3 / 2 : ℝ)) ≤ q := Real.rpow_le_rpow_of_nonpos hr hrr (by norm_num)
  have hsq : s * (2 * D / r) = 2 * D * q := by
    have : q = s / r := by
      simp only [q, s]
      rw [show (-(3 / 2 : ℝ)) = -(1 / 2) - 1 by norm_num, Real.rpow_sub_one hr.ne']
    rw [this]; ring
  have hxy : x ≠ y := by
    intro h
    have : r = 0 := by simp [r, h]
    linarith
  have hxy' : x ≠ y' := fun h => by
    have : r' = 0 := by simp [r', h]
    linarith
  -- the three pieces
  set w := x - y'
  have hw1 : 0 < w 1 := by
    simp [w, y', RoughSurfaceScattering.refl, pt]; linarith
  have hP := GCD.contDiffAt_Pimp k hk w hw1
  have hPd : DifferentiableAt ℝ (Pimp k 1) w := hP.differentiableAt (by simp)
  have h3 : HasFDerivAt (fun x' => Pimp k 1 (x' - y')) (fderiv ℝ (Pimp k 1) w) x := by
    have hsub : HasFDerivAt (fun x' : R2 => x' - y') (ContinuousLinearMap.id ℝ R2) x :=
      (hasFDerivAt_id x).sub_const y'
    have := hPd.hasFDerivAt.comp x hsub
    rw [ContinuousLinearMap.comp_id] at this
    exact this
  have h1 := (phi_diff k hk y x hxy).hasFDerivAt
  have h2 := (phi_diff k hk y' x hxy').hasFDerivAt
  have hG : (fun x' => Gimp k a 1 x' y) =
      fun x' => Phi k x' y + Phi k x' y' + Pimp k 1 (x' - y') := by
    funext x'; simp [Gimp, y']
  have hfd : fderiv ℝ (fun x' => Gimp k a 1 x' y) x =
      fderiv ℝ (fun x' => Phi k x' y) x + fderiv ℝ (fun x' => Phi k x' y') x +
        fderiv ℝ (Pimp k 1) w := by
    rw [hG]; exact ((h1.add h2).add h3).fderiv
  have hGx : Gimp k a 1 x y = Phi k x y + Phi k x y' + Pimp k 1 w := by simp [Gimp, y', w]
  obtain ⟨a1, a2⟩ := hC0 y x hr1
  obtain ⟨b1, b2⟩ := hC0 y' x hr1'
  have c1 := hC1 y x hr1
  have c2 := hC1 y' x hr1'
  obtain ⟨p1, p2, p3⟩ := hCp w hw1 hr1'
  have e1 : |C0| * r' ^ (-(1 / 2 : ℝ)) ≤ |C0| * s := mul_le_mul_of_nonneg_left hss (abs_nonneg _)
  have e2 : |Cp| * r' ^ (-(1 / 2 : ℝ)) ≤ |Cp| * s := mul_le_mul_of_nonneg_left hss (abs_nonneg _)
  have e3 : |C1| * r' ^ (-(3 / 2 : ℝ)) ≤ |C1| * q := mul_le_mul_of_nonneg_left hqq (abs_nonneg _)
  have e4 : |Cp| * r' ^ (-(3 / 2 : ℝ)) ≤ |Cp| * q := mul_le_mul_of_nonneg_left hqq (abs_nonneg _)
  have f1 : C0 * r ^ (-(1 / 2 : ℝ)) ≤ |C0| * s := mul_le_mul_of_nonneg_right (le_abs_self _) hs
  have f2 : C0 * r' ^ (-(1 / 2 : ℝ)) ≤ |C0| * r' ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have f3 : Cp * r' ^ (-(1 / 2 : ℝ)) ≤ |Cp| * r' ^ (-(1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have f4 : C1 * r ^ (-(3 / 2 : ℝ)) ≤ |C1| * q := mul_le_mul_of_nonneg_right (le_abs_self _) hq0
  have f5 : C1 * r' ^ (-(3 / 2 : ℝ)) ≤ |C1| * r' ^ (-(3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have f6 : Cp * r' ^ (-(3 / 2 : ℝ)) ≤ |Cp| * r' ^ (-(3 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hCs : (2 * |C0| + |Cp|) * s ≤ C * s := by
    apply mul_le_mul_of_nonneg_right _ hs
    have := abs_nonneg C1
    nlinarith [abs_nonneg C0, abs_nonneg Cp]
  refine ⟨?_, ?_, ?_⟩
  · rw [hGx]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    linarith
  · rw [hfd]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    linarith
  · -- transfer of the Sommerfeld bounds to the centre `y`
    have t2 := somm_transfer k (fun x' => Phi k x' y') y' y x r D _ _ hr rfl hxy' le_rfl
      (b2.trans (f2.trans e1)) (c2.trans (f5.trans e3))
    have hw' : ‖x - y'‖⁻¹ • (x - y') = ‖w‖⁻¹ • w := rfl
    have hf3 : fderiv ℝ (fun x' => Pimp k 1 (x' - y')) x = fderiv ℝ (Pimp k 1) w := h3.fderiv
    have p3' : ‖fderiv ℝ (fun x' => Pimp k 1 (x' - y')) x (‖x - y'‖⁻¹ • (x - y')) -
        I * k * Pimp k 1 (x - y')‖ ≤ |Cp| * q := by
      rw [hf3, hw']; exact p3.trans (f6.trans e4)
    have p2' : ‖fderiv ℝ (fun x' => Pimp k 1 (x' - y')) x‖ ≤ |Cp| * s := by
      rw [hf3]; exact p2.trans (f3.trans e2)
    have t3 := somm_transfer k (fun x' => Pimp k 1 (x' - y')) y' y x r D _ _ hr rfl hxy' le_rfl
      p2' p3'
    have e : fderiv ℝ (fun x' => Gimp k a 1 x' y) x (r⁻¹ • (x - y)) - I * k * Gimp k a 1 x y =
        (fderiv ℝ (fun x' => Phi k x' y) x (r⁻¹ • (x - y)) - I * k * Phi k x y) +
        (fderiv ℝ (fun x' => Phi k x' y') x (r⁻¹ • (x - y)) - I * k * Phi k x y') +
        (fderiv ℝ (fun x' => Pimp k 1 (x' - y')) x (r⁻¹ • (x - y)) - I * k * Pimp k 1 (x - y')) := by
      rw [hfd, hGx, ← hf3]
      simp only [ContinuousLinearMap.add_apply]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    have u1 : |C0| * s * (2 * D / r) = |C0| * (2 * D * q) := by rw [mul_assoc, hsq]
    have u2 : |Cp| * s * (2 * D / r) = |Cp| * (2 * D * q) := by rw [mul_assoc, hsq]
    have hpos : 0 ≤ (3 * |C0| + |C1| + 2 * |Cp|) * q + 2 * D * q * (2 * |C0| + 3 * |C1| + 2 * |Cp|) := by
      positivity
    have hC : C * q - (|C1| * q + (|C1| * q + |C0| * (2 * D * q)) + (|Cp| * q + |Cp| * (2 * D * q))) =
        (3 * |C0| + |C1| + 2 * |Cp|) * q + 2 * D * q * (2 * |C0| + 3 * |C1| + 2 * |Cp|) := by
      simp only [C]; ring
    linarith

end GS

end

section

open MeasureTheory Filter Topology Complex
open RoughSurfaceScattering

noncomputable section
namespace GS

lemma Gcd (k : ℝ) (hk : 0 < k) (a : ℝ) (y x : R2) (hay : a < y 1) (hx : a < x 1) (hne : x ≠ y) :
    ContDiffAt ℝ 2 (fun x' => Gimp k a 1 x' y) x := by
  have hj := Gimp_contDiffAt_offdiag k hk a x y hne hx hay
  have hm : ContDiffAt ℝ 2 (fun x' : R2 => (x', y)) x := contDiffAt_id.prodMk contDiffAt_const
  exact hj.comp x hm

lemma Gcd_y (k : ℝ) (hk : 0 < k) (a : ℝ) (y x : R2) (hay : a < y 1) (hx : a < x 1) (hne : x ≠ y) :
    ContDiffAt ℝ 2 (fun y' => Gimp k a 1 x y') y := by
  have hj := Gimp_contDiffAt_offdiag k hk a x y hne hx hay
  have hm : ContDiffAt ℝ 2 (fun y' : R2 => (x, y')) y := contDiffAt_const.prodMk contDiffAt_id
  exact hj.comp y hm

lemma sI_norm : ‖(sI.toContinuousLinearEquiv : R2 →L[ℝ] R2)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    show ‖sI u‖ ≤ 1 * ‖u‖
    rw [sI.norm_map, one_mul]

lemma sig_ne (x y : R2) (h : x 1 ≠ y 1) : x ≠ y := fun e => h (by rw [e])

theorem G_upper_rep (k : ℝ) (hk : 0 < k) (a : ℝ) (y : R2) (hay : a < y 1) (H : ℝ)
    (hyH : y 1 < H) :
    ∀ x ∈ Uplus H, Gimp k a 1 x y = 2 * ∫ t, dPhi_dy2 k x (pt t H) * Gimp k a 1 (pt t H) y := by
  set v : R2 → ℂ := fun x => Gimp k a 1 (sig x) y with hv
  have hs1 : ∀ x : R2, (sig x) 1 = -(x 1) := fun x => by simp [sig, pt]
  have hz : -H < (sig y) 1 := by rw [hs1]; linarith
  have hcd : ∀ x : R2, x 1 < (sig y) 1 → ContDiffAt ℝ 2 (fun x' => Gimp k a 1 x' y) (sig x) := by
    intro x hx
    rw [hs1] at hx
    exact Gcd k hk a y (sig x) hay (by rw [hs1]; linarith)
      (sig_ne _ _ (by rw [hs1]; linarith))
  have hvc : ContDiffOn ℝ 2 v {x | x 1 < (sig y) 1} := by
    intro x hx
    have := (hcd x hx).comp x
      ((sI.toContinuousLinearEquiv : R2 →L[ℝ] R2).contDiff.contDiffAt)
    exact this.contDiffWithinAt
  have hvH : IsHelmholtzOn {x | x 1 < (sig y) 1} k v := by
    intro x hx
    have hx' : x 1 < (sig y) 1 := hx
    rw [hs1] at hx'
    have := (Gimp_helmholtz_x k hk a 1 (Or.inl rfl) (sig x) y
      (sig_ne _ _ (by rw [hs1]; linarith)) (by rw [hs1]; linarith) (by linarith)).1
    simp only [hv]
    rw [lap_sig (fun x' => Gimp k a 1 x' y) x]
    exact this
  have hdec : ∃ C : ℝ, ∀ x : R2, x 1 ≤ -H → 1 ≤ ‖x - sig y‖ →
      ‖v x‖ ≤ C * ‖x - sig y‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x‖ ≤ C * ‖x - sig y‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x (‖x - sig y‖⁻¹ • (x - sig y)) - Complex.I * k * v x‖ ≤
        C * ‖x - sig y‖ ^ (-(3 / 2 : ℝ)) := by
    obtain ⟨C, hC⟩ := G_somm k hk a y hay H hyH
    refine ⟨C, fun x hx1 hxz => ?_⟩
    have hn : ‖x - sig y‖ = ‖sig x - y‖ := by
      rw [← norm_sig (x - sig y), ← sig_sub, sig_sig]
    have hH' : H ≤ (sig x) 1 := by rw [hs1]; linarith
    rw [hn] at hxz ⊢
    obtain ⟨c1, c2, c3⟩ := hC (sig x) hH' hxz
    have hd : DifferentiableAt ℝ (fun x' => Gimp k a 1 x' y) (sig x) :=
      (hcd x (by rw [hs1]; linarith)).differentiableAt (by norm_num)
    have hfd := fderiv_sig (fun x' => Gimp k a 1 x' y) x hd
    refine ⟨c1, ?_, ?_⟩
    · simp only [hv]; rw [hfd]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) sI_norm).trans c2
    · simp only [hv]; rw [hfd]
      have e : (sI.toContinuousLinearEquiv : R2 →L[ℝ] R2) (‖sig x - y‖⁻¹ • (x - sig y)) =
          ‖sig x - y‖⁻¹ • (sig x - y) := by
        show sI _ = _
        rw [sI_apply, ← sig_smul, ← sig_sub, sig_sig]
      rw [ContinuousLinearMap.comp_apply, e]
      exact c3
  have hrep := halfplane_dprc_of_sommerfeld k hk (-H) (sig y) hz v hvc hvH hdec
  intro x hx
  have hx' : sig x ∈ Uminus (-H) := by
    show (sig x) 1 < -H
    have : H < x 1 := hx
    rw [hs1]; linarith
  have e := hrep (sig x) hx'
  simp only [hv, sig_sig] at e
  rw [e]
  have : ∀ t, dPhi_dy2 k (sig x) (pt t (-H)) * Gimp k a 1 (sig (pt t (-H))) y =
      -(dPhi_dy2 k x (pt t H) * Gimp k a 1 (pt t H) y) := fun t => by
    have h1 := dPhi_reflect k x t H
    rw [show pt (x 0) (-(x 1)) = sig x from rfl] at h1
    rw [h1, sig_pt, neg_neg]; ring
  simp_rw [this, integral_neg]; ring

end GS

end

section

open MeasureTheory Filter Topology Complex
open RoughSurfaceScattering

noncomputable section
namespace GS

lemma opn (L : R2 →L[ℝ] ℂ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ v : R2, ‖v‖ ≤ 1 → ‖L v‖ ≤ M) :
    ‖L‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn := norm_pos_iff.mpr hv
  have := h (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  rw [map_smul, norm_smul, norm_inv, norm_norm] at this
  calc ‖L v‖ = ‖v‖ * (‖v‖⁻¹ * ‖L v‖) := by field_simp
    _ ≤ ‖v‖ * M := by gcongr
    _ = M * ‖v‖ := mul_comm _ _

lemma ub (k : ℝ) (hk : 0 < k) (a : ℝ) (y : R2) (hay : a < y 1) (H : ℝ) (hyH : y 1 < H) :
    ∃ M ≥ (0 : ℝ), ∀ t : ℝ, ∀ y' ∈ Metric.ball y (min ((H - y 1) / 2) ((y 1 - a) / 2)),
      a < y' 1 ∧ y' 1 < H ∧ pt t H ≠ y' ∧
      ‖Gimp k a 1 (pt t H) y'‖ ≤ M ∧ ‖fderiv ℝ (fun y'' => Gimp k a 1 (pt t H) y'') y'‖ ≤ M := by
  obtain ⟨C, hC⟩ := Gimp_offdiag_decay k hk a H ((H - y 1) / 2) (by linarith)
  refine ⟨|C|, abs_nonneg _, fun t y' hy' => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy'
  have h1 := (PL.norm1_le (y' - y)).trans_lt hy'
  have hm1 : min ((H - y 1) / 2) ((y 1 - a) / 2) ≤ (H - y 1) / 2 := min_le_left _ _
  have hm2 : min ((H - y 1) / 2) ((y 1 - a) / 2) ≤ (y 1 - a) / 2 := min_le_right _ _
  simp only [PiLp.sub_apply] at h1
  obtain ⟨l1, l2⟩ := abs_lt.mp h1
  have ha' : a < y' 1 := by linarith
  have hH' : y' 1 < H := by linarith
  have hpt : (pt t H) 1 = H := by simp [pt]
  have hne : pt t H ≠ y' := sig_ne _ _ (by rw [hpt]; linarith)
  have hd : (H - y 1) / 2 ≤ ‖pt t H - y'‖ := by
    have := PL.norm1_le (pt t H - y')
    simp only [PiLp.sub_apply, hpt] at this
    rw [abs_of_pos (by linarith)] at this
    linarith
  have hle : ∀ u : ℝ, C * (1 + |u|) ^ (-(3 / 2 : ℝ)) ≤ |C| := fun u => by
    have h0 : (1 + |u|) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg u]) (by norm_num)
    have h00 : 0 ≤ (1 + |u|) ^ (-(3 / 2 : ℝ)) := by positivity
    nlinarith [le_abs_self C, abs_nonneg C]
  refine ⟨ha', hH', hne, ?_, ?_⟩
  · obtain ⟨c1, -⟩ := hC (pt t H) y' (by rw [hpt]; linarith) (by rw [hpt]) ha' hH'.le hd 0 (by simp)
    exact c1.trans (hle _)
  · refine opn _ _ (abs_nonneg _) fun v hv => ?_
    obtain ⟨-, -, -, c4, -⟩ := hC (pt t H) y' (by rw [hpt]; linarith) (by rw [hpt]) ha' hH'.le hd v hv
    exact c4.trans (hle _)

def J (k a : ℝ) : R2 × R2 → ℂ := fun p => Gimp k a 1 p.1 p.2

lemma fy_eq (k : ℝ) (hk : 0 < k) (a : ℝ) (x y : R2) (hay : a < y 1) (hx : a < x 1) (hne : x ≠ y) :
    fderiv ℝ (fun y' => Gimp k a 1 x y') y =
      (fderiv ℝ (J k a) (x, y)).comp (ContinuousLinearMap.inr ℝ R2 R2) := by
  have hJ : DifferentiableAt ℝ (J k a) (x, y) :=
    (Gimp_contDiffAt_offdiag k hk a x y hne hx hay).differentiableAt (by norm_num)
  exact (hJ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).fderiv

lemma line_cont (k : ℝ) (hk : 0 < k) (a : ℝ) (y : R2) (hay : a < y 1) (H : ℝ) (hyH : y 1 < H) :
    Continuous fun t => Gimp k a 1 (pt t H) y := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hpt : (pt t H) 1 = H := by simp [pt]
  have := (Gcd k hk a y (pt t H) hay (by rw [hpt]; linarith)
    (sig_ne _ _ (by rw [hpt]; linarith))).continuousAt
  exact this.comp (f := fun t : ℝ => (pt t H : R2)) (cont_line H).continuousAt

theorem main (k : ℝ) (hk : 0 < k) (a : ℝ) (y : R2) (hay : a < y 1)
    (H : ℝ) (hyH : y 1 < H) :
    (∃ (h0 : ℝ) (φ : ℝ → ℂ), MemLp φ ⊤ volume ∧ Uplus h0 ⊆ Uplus H ∧
      ∀ x ∈ Uplus h0, Gimp k a 1 x y = 2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t) ∧
    ∀ v : R2, ∃ (h0 : ℝ) (φ : ℝ → ℂ), MemLp φ ⊤ volume ∧ Uplus h0 ⊆ Uplus H ∧
      ∀ x ∈ Uplus h0, fderiv ℝ (fun y' => Gimp k a 1 x y') y v =
        2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t := by
  obtain ⟨M, hM0, hM⟩ := ub k hk a y hay H hyH
  set δ := min ((H - y 1) / 2) ((y 1 - a) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hyb : y ∈ Metric.ball y δ := Metric.mem_ball_self hδ0
  have hpt : ∀ t, (pt t H) 1 = H := fun t => by simp [pt]
  -- measurability of the derivative traces
  have hFm : ∀ y' ∈ Metric.ball y δ,
      (fun t => fderiv ℝ (fun y'' => Gimp k a 1 (pt t H) y'') y') =
        fun t => (fderiv ℝ (J k a) (pt t H, y')).comp (ContinuousLinearMap.inr ℝ R2 R2) := by
    intro y' hy'
    funext t
    obtain ⟨ha', hH', hne, -, -⟩ := hM t y' hy'
    exact fy_eq k hk a (pt t H) y' ha' (by rw [hpt]; linarith) hne
  have hmeas : ∀ y' ∈ Metric.ball y δ,
      Measurable fun t => fderiv ℝ (fun y'' => Gimp k a 1 (pt t H) y'') y' := by
    intro y' hy'
    rw [hFm y' hy']
    have h1 : Measurable fun t : ℝ => ((pt t H : R2), y') :=
      (cont_line H).measurable.prodMk measurable_const
    exact ((ContinuousLinearMap.compL ℝ R2 (R2 × R2) ℂ).flip
      (ContinuousLinearMap.inr ℝ R2 R2)).continuous.measurable.comp
      ((measurable_fderiv ℝ (J k a)).comp h1)
  refine ⟨⟨H, fun t => Gimp k a 1 (pt t H) y, ?_, subset_rfl, G_upper_rep k hk a y hay H hyH⟩,
    fun v => ⟨H, fun t => fderiv ℝ (fun y' => Gimp k a 1 (pt t H) y') y v, ?_, subset_rfl, ?_⟩⟩
  · exact memLp_top_of_bound (line_cont k hk a y hay H hyH).aestronglyMeasurable M
      (ae_of_all _ fun t => (hM t y hyb).2.2.2.1)
  · refine memLp_top_of_bound ?_ (M * ‖v‖) (ae_of_all _ fun t => ?_)
    · exact ((ContinuousLinearMap.apply ℝ ℂ v).continuous.measurable.comp
        (hmeas y hyb)).aestronglyMeasurable
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM t y hyb).2.2.2.2 (norm_nonneg _))
  · intro x hx
    have hx1 : H < x 1 := hx
    set K : ℝ → ℂ := fun t => dPhi_dy2 k x (pt t H)
    have hK : Integrable K := kernel_int_up k hk x H hx1
    have hKc : Continuous K := (dPhi_line_decay k hk H x hx1).1
    let F : R2 → ℝ → ℂ := fun y' t => K t * Gimp k a 1 (pt t H) y'
    let F' : R2 → ℝ → R2 →L[ℝ] ℂ := fun y' t => K t • fderiv ℝ (fun y'' => Gimp k a 1 (pt t H) y'') y'
    have hbi : Integrable fun t => ‖K t‖ * M := hK.norm.mul_const M
    have hF'm : AEStronglyMeasurable (F' y) volume :=
      (hKc.measurable.smul (hmeas y hyb)).aestronglyMeasurable
    have hF'b : ∀ t, ∀ y' ∈ Metric.ball y δ, ‖F' y' t‖ ≤ ‖K t‖ * M := fun t y' hy' => by
      simp only [F']; rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hM t y' hy').2.2.2.2 (norm_nonneg _)
    have hI := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
      (bound := fun t => ‖K t‖ * M) (Metric.ball_mem_nhds y hδ0)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds y hδ0) fun y' hy' =>
        (hKc.mul (by
          obtain ⟨ha', hH', -, -, -⟩ := hM 0 y' hy'
          exact line_cont k hk a y' ha' H hH')).aestronglyMeasurable)
      ((hbi.mono' (hKc.mul (line_cont k hk a y hay H hyH)).aestronglyMeasurable
        (ae_of_all _ fun t => by
          simp only [F]; rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hM t y hyb).2.2.2.1 (norm_nonneg _))))
      hF'm (ae_of_all _ hF'b) hbi
      (ae_of_all _ fun t y' hy' => by
        obtain ⟨ha', hH', hne, -, -⟩ := hM t y' hy'
        have hd := (Gcd_y k hk a y' (pt t H) ha' (by rw [hpt]; linarith) hne).differentiableAt
          (by norm_num)
        exact hd.hasFDerivAt.const_mul (K t))
    have hev : (fun y' => Gimp k a 1 x y') =ᶠ[𝓝 y] fun y' => 2 * ∫ t, F y' t :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds y hδ0) fun y' hy' => by
        obtain ⟨ha', hH', -, -, -⟩ := hM 0 y' hy'
        exact G_upper_rep k hk a y' ha' H hH' x hx
    rw [hev.fderiv_eq, (hI.const_mul (2 : ℂ)).fderiv, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.integral_apply (hbi.mono' hF'm (ae_of_all _ fun t => hF'b t y hyb)) v,
      smul_eq_mul]
    simp only [F', ContinuousLinearMap.smul_apply, smul_eq_mul, K]

end GS

end


open MeasureTheory Set Metric Filter Topology
open RoughSurfaceScattering

theorem solution (k : ℝ) (hk : 0 < k) (a : ℝ) (y : R2) (hay : a < y 1)
    (H : ℝ) (hyH : y 1 < H) :
    (∃ (h0 : ℝ) (φ : ℝ → ℂ), MemLp φ ⊤ volume ∧ Uplus h0 ⊆ Uplus H ∧
      ∀ x ∈ Uplus h0, Gimp k a 1 x y = 2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t) ∧
    ∀ v : R2, ∃ (h0 : ℝ) (φ : ℝ → ℂ), MemLp φ ⊤ volume ∧ Uplus h0 ⊆ Uplus H ∧
      ∀ x ∈ Uplus h0, fderiv ℝ (fun y' => Gimp k a 1 x y') y v =
        2 * ∫ t, dPhi_dy2 k x (pt t h0) * φ t :=
  GS.main k hk a y hay H hyH
