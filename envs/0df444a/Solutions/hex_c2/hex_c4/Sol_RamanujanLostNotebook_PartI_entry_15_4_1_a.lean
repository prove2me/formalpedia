-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_4_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:53:56.763975+00:00
-- url     : https://prove2.me/submissions/b3c50934-63d5-4da3-908e-218fb60454c4

import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_55.hex_d3.Def_RamanujanLostNotebook_PartI_ch15_ch15Epsilon
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_6d.hex_e7.Def_RamanujanLostNotebook_PartI_ch15_ch15U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
import Definitions.hex_8c.hex_16.Def_RNotes_PartI_Chapter03_Entry_3_2_4
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_4_1_a`

Title: Order-five elliptic representation a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.4.1, p. 333, eq. (15.4.1).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartI.Chapter15
open Filter Set intervalIntegral
open scoped Topology
open RNotes.PartI.Chapter01.Entry_1_3_1_Products (U residueProduct U_ne_zero)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitR rrUnitC rrUnitR_cast rrUnitR_pos qPochR_cast F_eq_rrUnitC)
open RNotes.PartI.Chapter02.ProductDerivative

noncomputable section

-- The following RR derivative machinery is taken from the pinned
-- Chapter15/Entry_15_6_3.lean, without depending on its private names.
private theorem disk {q : ℝ} (hq : domain q) : ‖(q : ℂ)‖ < 1 := by
  simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq.1] using hq.2

private theorem domPow {q : ℝ} (hq : domain q) : domain (q^5) :=
  ⟨pow_pos hq.1 _, pow_lt_one₀ hq.1.le hq.2 (by decide)⟩

private theorem f_cast {q : ℝ} (hq : domain q) :
    (f q : ℂ) = qPochhammerInfinity (q:ℂ) (q:ℂ) := by
  have he := qPochR_cast q q (by simpa [abs_of_pos hq.1] using hq.2)
  change (RNotes.PartI.Chapter02.qPochR q q : ℂ) =
    qPochhammerInfinity (q:ℂ) (q:ℂ) at he
  unfold f
  rw [← he]
  simp

private theorem f_pos {q : ℝ} (hq : domain q) : 0 < f q := by
  have ha : |q| < 1 := by simpa [abs_of_pos hq.1] using hq.2
  have he := congrArg Complex.re (qPochR_cast q q ha)
  have he' : RNotes.PartI.Chapter02.qPochR q q = f q := by
    simpa [f] using he
  rw [← he']
  exact RNotes.PartI.Chapter02.qPochR_pos q q ha ha

private theorem U_eq (z : ℂ) : U z = rrUnitC z := by
  simp [U, residueProduct, rrUnitC]

private theorem U_cast {q : ℝ} (hq : domain q) :
    (rrUnitR q : ℂ) = U (q:ℂ) := by
  rw [U_eq]
  exact rrUnitR_cast q (by simpa [abs_of_pos hq.1] using hq.2)

private theorem u_as (q : ℝ) : u q = q^((1:ℝ)/5) * (U (q:ℂ)).re := by
  simp only [u, U, residueProduct, pow_one] <;> rfl

private theorem u_pos {q : ℝ} (hq : domain q) : 0 < u q := by
  rw [u_as, ← U_cast hq, Complex.ofReal_re]
  exact mul_pos (Real.rpow_pos_of_pos hq.1 _)
    (rrUnitR_pos q (by simpa [abs_of_pos hq.1] using hq.2))

private def K (q : ℝ) : ℝ := f q^5/(q*f (q^5))
private def dU (q : ℝ) : ℝ := u q*K q/5

private theorem U_real_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt (fun t : ℝ => (U (t:ℂ)).re)
      ((rrUnitR q)*(f q^5/f (q^5)-1)/(5*q)) q := by
  let C := RNotes.PartI.Chapter03.C
  have hC (z : ℂ) (hz : ‖z‖ < 1) : C z = 1/U z := by
    change 1/RNotes.PartI.Chapter03.F z = _
    rw [F_eq_rrUnitC z hz, ← U_eq z]
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq.1.ne'
  have hU := U_ne_zero (q:ℂ) (disk hq)
  obtain ⟨c,hd,he⟩ := RNotes.PartI.Chapter03.Entry_3_2_4.entry_3_2_4 (q:ℂ) (disk hq)
  change HasDerivAt C c (q:ℂ) at hd
  change 5*(q:ℂ)*c = (1-qPochhammerInfinity (q:ℂ) (q:ℂ)^5 /
    qPochhammerInfinity ((q:ℂ)^5) ((q:ℂ)^5))*C (q:ℂ) at he
  have hc0 : C (q:ℂ) ≠ 0 := by rw [hC _ (disk hq)]; exact div_ne_zero one_ne_zero hU
  have hnear : ∀ᶠ z : ℂ in 𝓝 (q:ℂ), ‖z‖ < 1 :=
    (continuousAt_id.norm.tendsto.eventually (isOpen_Iio.mem_nhds (disk hq)))
  have heq : U =ᶠ[𝓝 (q:ℂ)] (fun z => (C z)⁻¹) := by
    filter_upwards [hnear] with z hz
    rw [hC z hz]
    simp
  have hder : HasDerivAt U (-c/(C (q:ℂ))^2) (q:ℂ) := by
    exact (hd.inv hc0).congr_of_eventuallyEq heq
  have hc : c = (1-qPochhammerInfinity (q:ℂ) (q:ℂ)^5 /
        qPochhammerInfinity ((q:ℂ)^5) ((q:ℂ)^5))*C (q:ℂ)/(5*(q:ℂ)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num : (5:ℂ) ≠ 0) hqC)).2
    linear_combination he
  have hval : -c/(C (q:ℂ))^2 =
      ((rrUnitR q*(f q^5/f (q^5)-1)/(5*q) : ℝ):ℂ) := by
    rw [hc, hC _ (disk hq), ← Complex.ofReal_pow, ← f_cast hq,
      ← f_cast (domPow hq), ← U_cast hq]
    push_cast
    have hU' : (rrUnitR q:ℂ) ≠ 0 := by rwa [U_cast hq]
    field_simp [hqC, hU', show (f (q^5):ℂ) ≠ 0 by exact_mod_cast (f_pos (domPow hq)).ne'] <;> ring
  rw [hval] at hder
  simpa only [Complex.ofReal_re] using hder.real_of_complex

private theorem u_deriv {q : ℝ} (hq : domain q) : HasDerivAt u (dU q) q := by
  have hr : HasDerivAt (fun t : ℝ => t^((1:ℝ)/5))
      ((1/5)*q^((1:ℝ)/5-1)) q :=
    Real.hasDerivAt_rpow_const (Or.inl hq.1.ne')
  have hd := hr.mul (U_real_deriv hq)
  have hf : u = ((fun t : ℝ => t^((1:ℝ)/5)) *
      (fun t : ℝ => (U (t:ℂ)).re)) := by
    funext t
    exact u_as t
  rw [← hf] at hd
  have hval : (1/5)*q^((1:ℝ)/5-1)*(U (q:ℂ)).re +
      q^((1:ℝ)/5)*(rrUnitR q*(f q^5/f (q^5)-1)/(5*q)) = dU q := by
    rw [Real.rpow_sub hq.1, Real.rpow_one, ← U_cast hq, Complex.ofReal_re]
    unfold dU K
    rw [u_as, ← U_cast hq, Complex.ofReal_re]
    field_simp [hq.1.ne', (f_pos (domPow hq)).ne'] <;> ring
  rw [hval] at hd
  exact hd

private theorem e154_f_bridge (t : ℝ) : ch15F t = f t := rfl

private theorem e154_u_bridge (t : ℝ) : ch15U t = u t := rfl

private theorem e154_f_cont (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ContinuousAt f t := by
  have hn : ‖(t : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] using h1
  exact (hasDerivAt_fm hn).real_of_complex.continuousAt

private theorem e154_U_cont (z : ℂ) (hz : ‖z‖ < 1) : ContinuousAt U z := by
  change ContinuousAt (fun w : ℂ =>
    movingProduct 1 5 w * movingProduct 4 5 w /
      (movingProduct 2 5 w * movingProduct 3 5 w)) z
  exact ((hasDerivAt_movingProduct 1 5 (by decide) (by decide) hz).continuousAt.mul
    (hasDerivAt_movingProduct 4 5 (by decide) (by decide) hz).continuousAt).div
    ((hasDerivAt_movingProduct 2 5 (by decide) (by decide) hz).continuousAt.mul
      (hasDerivAt_movingProduct 3 5 (by decide) (by decide) hz).continuousAt)
    (mul_ne_zero (movingProduct_ne_zero 2 5 (by decide) (by decide) hz)
      (movingProduct_ne_zero 3 5 (by decide) (by decide) hz))

private theorem e154_u_cont (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ContinuousAt u t := by
  have hn : ‖(t : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] using h1
  have hC : ContinuousAt (fun y : ℝ => U (y : ℂ)) t :=
    ContinuousAt.comp' (f := fun y : ℝ => (y : ℂ)) (x := t)
      (e154_U_cont (t : ℂ) hn) Complex.continuous_ofReal.continuousAt
  have hR : ContinuousAt (fun y : ℝ => (U (y : ℂ)).re) t :=
    ContinuousAt.comp' (f := fun y : ℝ => U (y : ℂ)) (x := t)
      Complex.continuous_re.continuousAt hC
  have hp : ContinuousAt (fun y : ℝ => y ^ ((1 : ℝ)/5)) t :=
    Real.continuousAt_rpow_const t _ (Or.inr (by norm_num))
  have hf : u = ((fun y : ℝ => y ^ ((1 : ℝ)/5)) *
      (fun y : ℝ => (U (y : ℂ)).re)) := by
    funext y
    exact u_as y
  rw [hf]
  exact hp.mul hR

private theorem e154_u_zero : u 0 = 0 := by
  rw [u_as, Real.zero_rpow (by norm_num : (1 : ℝ)/5 ≠ 0), zero_mul]

private theorem e154_u_nonneg (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    0 ≤ u t := by
  rcases h0.eq_or_lt with h | h
  · rw [← h, e154_u_zero]
  · exact (u_pos ⟨h,h1⟩).le

private theorem e154_f_eq_E (t : ℝ) (h : domain t) :
    f t = RNotes.PartI.Chapter02.T1RRAnalytic.E t := by
  have hc := RNotes.PartI.Chapter02.T1RRAnalytic.poch_cast t t
    (by simpa only [abs_of_pos h.1] using h.2)
  unfold f
  rw [← hc, Complex.ofReal_re]

private theorem e154_u_eq_R (t : ℝ) (h : domain t) :
    u t = RNotes.PartI.Chapter02.R t := by
  rw [u_as, ← U_cast h, Complex.ofReal_re]
  exact (RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit t h.1 h.2).symm

private theorem e154_fifth (t : ℝ) (h : domain t) :
    1/(u t)^5 - (u t)^5 - 11 = f t^6/(t*f (t^5)^6) := by
  rw [e154_u_eq_R t h, e154_f_eq_E t h, e154_f_eq_E (t^5) (domPow h)]
  exact RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real t h.1 h.2

private def p154 : ℝ := ch15Epsilon ^ (5 : ℕ)
private def c154 : ℝ := Real.rpow 5 (3/4 : ℝ)
private def m154 : ℝ := 1/(p154*c154^2)

private theorem e154_eps_pos : 0 < ch15Epsilon := by
  unfold ch15Epsilon
  positivity

private theorem e154_p_formula : p154 = (11+5*Real.sqrt 5)/2 := by
  unfold p154 ch15Epsilon
  have hs : (Real.sqrt (5:ℝ))^2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination
    (((Real.sqrt (5:ℝ))^3 + 5*(Real.sqrt 5)^2 + 15*Real.sqrt 5 + 35)/32)*hs

private theorem e154_p_pos : 0 < p154 := pow_pos e154_eps_pos _

private theorem e154_p_gt : 1 < p154 := by
  rw [e154_p_formula]
  linarith [Real.sqrt_nonneg (5:ℝ)]

private theorem e154_c_pos : 0 < c154 :=
  Real.rpow_pos_of_pos (by norm_num) _

private theorem e154_c_rpow : c154^2 = (5 : ℝ) ^ (3/2 : ℝ) := by
  change ((5 : ℝ) ^ (3/4 : ℝ))^2 = (5 : ℝ) ^ (3/2 : ℝ)
  calc
    _ = (5 : ℝ) ^ ((3/4 : ℝ) * (2 : ℕ)) :=
      (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5) (3/4 : ℝ) 2).symm
    _ = _ := by rw [show (3/4 : ℝ) * (2 : ℕ) = 3/2 by norm_num]

private theorem e154_c_sq : c154^2 = 5*Real.sqrt 5 := by
  rw [e154_c_rpow, show (3/2 : ℝ) = 1+1/2 by norm_num,
    Real.rpow_add (by norm_num : (0 : ℝ) < 5) 1 (1/2),
    Real.rpow_one, ← Real.sqrt_eq_rpow]

private theorem e154_p_poly : p154^2-11*p154-1=0 := by
  rw [e154_p_formula]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem e154_pc : p154*c154^2=p154^2+1 := by
  rw [e154_p_formula,e154_c_sq]
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem e154_m_eq :
    m154 = 1/ch15Epsilon^5 * Real.rpow 5 (-3/2 : ℝ) := by
  change 1/(p154*c154^2) = 1/ch15Epsilon^5 * (5 : ℝ)^(-3/2 : ℝ)
  rw [e154_c_rpow, show (-3/2 : ℝ) = -(3/2) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5) (3/2 : ℝ)]
  unfold p154
  simp only [one_div, mul_inv]

private theorem e154_m_pos : 0 < m154 := by
  unfold m154
  exact one_div_pos.mpr (mul_pos e154_p_pos (pow_pos e154_c_pos _))

private theorem e154_m_lt : m154 < 1 := by
  have hc : 1 < c154^2 := by
    rw [e154_c_sq]
    have hs : 0 ≤ Real.sqrt (5:ℝ) := Real.sqrt_nonneg _
    have hss : (Real.sqrt (5:ℝ))^2=5 := Real.sq_sqrt (by norm_num)
    by_contra! h
    have hh : Real.sqrt (5:ℝ) ≤ 1 := by linarith
    have hh' := mul_le_mul hh hh hs (by norm_num : (0:ℝ) ≤ 1)
    nlinarith
  unfold m154
  apply (div_lt_iff₀ (mul_pos e154_p_pos (pow_pos e154_c_pos _))).2
  have hpc : p154 < p154*c154^2 := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hc e154_p_pos
  simpa only [one_mul] using e154_p_gt.trans hpc

private def x154 (t : ℝ) : ℝ := Real.sqrt (p154*(u t)^5)
private def angle154 (t : ℝ) : ℝ := Real.arccos (x154 t)
private def kernel154 (v : ℝ) : ℝ := 1/Real.sqrt (1-m154*Real.sin v^2)
private def prim154 (t : ℝ) : ℝ :=
  2*(∫ v in angle154 t..Real.pi/2, kernel154 v)
private def integrand154 (t : ℝ) : ℝ :=
  f t^2*f (t^5)^2/Real.sqrt t

private theorem e154_x_eq (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    x154 t = Real.rpow (ch15Epsilon*u t) (5/2 : ℝ) := by
  have h := mul_nonneg e154_eps_pos.le (e154_u_nonneg t h0 h1)
  unfold x154 p154
  rw [← mul_pow,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul h]
  norm_num

private theorem e154_rad_pos (v : ℝ) : 0 < 1-m154*Real.sin v^2 := by
  have hs : Real.sin v^2 ≤ 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq v,sq_nonneg (Real.cos v)]
  apply sub_pos.mpr
  exact (mul_le_mul_of_nonneg_left hs e154_m_pos.le).trans_lt
    (by simpa only [mul_one] using e154_m_lt)

private theorem e154_kernel_cont : Continuous kernel154 := by
  unfold kernel154
  apply Continuous.div continuous_const
  · fun_prop
  · intro v
    exact (Real.sqrt_pos.2 (e154_rad_pos v)).ne'

private theorem e154_int_deriv (a : ℝ) :
    HasDerivAt (fun v : ℝ => ∫ y in v..Real.pi/2, kernel154 y)
      (-kernel154 a) a := by
  exact intervalIntegral.integral_hasDerivAt_left
    (e154_kernel_cont.intervalIntegrable a (Real.pi/2))
    e154_kernel_cont.stronglyMeasurable.stronglyMeasurableAtFilter
    e154_kernel_cont.continuousAt

private theorem e154_prim_cont (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ContinuousAt prim154 t := by
  have hx : ContinuousAt x154 t :=
    (((e154_u_cont t h0 h1).pow 5).const_mul p154).sqrt
  have ha : ContinuousAt angle154 t :=
    ContinuousAt.comp' (f := x154) (x := t) Real.continuous_arccos.continuousAt hx
  have hb : ContinuousAt (fun y : ℝ => ∫ v in angle154 y..Real.pi/2, kernel154 v) t :=
    ContinuousAt.comp' (f := angle154) (x := t)
      (e154_int_deriv (angle154 t)).continuousAt ha
  exact hb.const_mul 2

private theorem e154_prim_zero : prim154 0 = 0 := by
  simp [prim154,angle154,x154,e154_u_zero,Real.arccos_zero]

-- On the open interval the fifth-power relation gives the two
-- positive factors of the radical, and fixes the branch of arccos.
set_option maxHeartbeats 4000000 in
private theorem e154_prim_deriv (t : ℝ) (h : domain t) :
    HasDerivAt prim154 (c154*integrand154 t) t := by
  let a := f t
  let b := f (t^5)
  let w := (u t)^5
  let x := x154 t
  let s := Real.sqrt t
  let d := Real.sqrt (1-x^2)
  let e := Real.sqrt (1-m154*Real.sin (angle154 t)^2)
  have ha : 0 < a := f_pos h
  have hb : 0 < b := f_pos (domPow h)
  have hw : 0 < w := pow_pos (u_pos h) _
  have hp := e154_p_pos
  have hc := e154_c_pos
  have ht := h.1
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs2 : s^2=t := Real.sq_sqrt ht.le
  have hx : 0 < x := Real.sqrt_pos.2 (mul_pos hp hw)
  have hx2 : x^2=p154*w := Real.sq_sqrt (mul_nonneg hp.le hw.le)
  have h5 : 1/w-w-11=a^6/(t*b^6) := e154_fifth t h
  have hgap : 1-11*w-w^2 = w*(a^6/(t*b^6)) := by
    calc
      _ = w*(1/w-w-11) := by field_simp [hw.ne'] <;> ring
      _ = _ := by rw [h5]
  have hfactor : (1-p154*w)*(p154+w)=p154*(1-11*w-w^2) := by
    linear_combination -w*e154_p_poly
  have hgap_pos : 0 < 1-11*w-w^2 := by
    rw [hgap]
    exact mul_pos hw (div_pos (pow_pos ha _) (mul_pos ht (pow_pos hb _)))
  have hleft : 0 < 1-p154*w := by
    by_contra! hn
    have hnon := mul_nonpos_of_nonpos_of_nonneg hn (add_nonneg hp.le hw.le)
    rw [hfactor] at hnon
    exact (not_lt_of_ge hnon) (mul_pos hp hgap_pos)
  have hdarg : 0 < 1-x^2 := by rw [hx2]; exact hleft
  have hx1 : x < 1 := by
    by_contra! hn
    have hh := mul_le_mul hn hn (by norm_num : (0:ℝ) ≤ 1) hx.le
    nlinarith
  have hcos : Real.cos (angle154 t)=x :=
    Real.cos_arccos (by linarith : (-1:ℝ) ≤ x) hx1.le
  have hsin : Real.sin (angle154 t)^2=1-x^2 := by
    have hh := Real.sin_sq_add_cos_sq (angle154 t)
    rw [hcos] at hh
    linarith only [hh]
  have hrad : 1-m154*Real.sin (angle154 t)^2=(p154+w)/c154^2 := by
    rw [hsin,hx2]
    unfold m154
    calc
      _ = (p154*c154^2-(1-p154*w))/(p154*c154^2) := by
        field_simp [hp.ne',hc.ne'] <;> ring
      _ = _ := by
        have hn : p154*c154^2-(1-p154*w) = p154*(p154+w) := by
          linear_combination e154_pc
        rw [hn]
        field_simp [hp.ne',hc.ne'] <;> ring
  have hd : 0 < d := Real.sqrt_pos.2 hdarg
  have he : 0 < e := Real.sqrt_pos.2 (e154_rad_pos _)
  have hd2 : d^2=1-x^2 := Real.sq_sqrt hdarg.le
  have he2 : e^2=(p154+w)/c154^2 :=
    (Real.sq_sqrt (e154_rad_pos (angle154 t)).le).trans hrad
  have hprod_sq : (d*e)^2=(x*a^3/(c154*s*b^3))^2 := by
    calc
      _ = (1-p154*w)*((p154+w)/c154^2) := by
        rw [mul_pow,hd2,he2,hx2]
      _ = p154*(1-11*w-w^2)/c154^2 := by
        rw [← mul_div_assoc,hfactor]
      _ = _ := by
        rw [hgap]
        simp only [div_pow,mul_pow,hs2,hx2]
        field_simp [hc.ne',ht.ne',hb.ne'] <;> ring
  have hprod : d*e=x*a^3/(c154*s*b^3) := by
    apply (mul_self_inj_of_nonneg (mul_nonneg hd.le he.le)
      (div_nonneg (mul_nonneg hx.le (pow_nonneg ha.le _))
        (mul_nonneg (mul_nonneg hc.le hs.le) (pow_nonneg hb.le _)))).mp
    simpa only [pow_two] using hprod_sq
  have hwd : HasDerivAt (fun y : ℝ => (u y)^5)
      (w*a^5/(t*b)) t := by
    have hd' := (u_deriv h).pow 5
    change HasDerivAt (fun y : ℝ => (u y)^5)
      ((5 : ℝ)*(u t)^4*dU t) t at hd'
    have hv : (5 : ℝ)*(u t)^4*dU t = w*a^5/(t*b) := by
      change (5 : ℝ)*(u t)^4*(u t*(a^5/(t*b))/5) =
        (u t)^5*a^5/(t*b)
      field_simp [ht.ne',hb.ne'] <;> ring
    rw [hv] at hd'
    exact hd'
  have hxd : HasDerivAt x154 (p154*(w*a^5/(t*b))/(2*x)) t := by
    exact (hwd.const_mul p154).sqrt (mul_ne_zero hp.ne' hw.ne')
  have had : HasDerivAt angle154
      (-(1/d)*(p154*(w*a^5/(t*b))/(2*x))) t := by
    exact (Real.hasDerivAt_arccos (by linarith : x ≠ -1) hx1.ne).comp t hxd
  have hprim := ((e154_int_deriv (angle154 t)).comp t had).const_mul (2:ℝ)
  change HasDerivAt prim154
    (2*(-(1/e)*(-(1/d)*(p154*(w*a^5/(t*b))/(2*x))))) t at hprim
  have hval :
      2*(-(1/e)*(-(1/d)*(p154*(w*a^5/(t*b))/(2*x)))) =
        c154*integrand154 t := by
    change _ = c154*(a^2*b^2/s)
    calc
      _ = p154*w*a^5/(t*b*x*(d*e)) := by
        field_simp [hd.ne',he.ne',ht.ne',hb.ne',hx.ne'] <;> ring
      _ = _ := by
        rw [hprod,← hx2,← hs2]
        field_simp [hx.ne',ha.ne',hb.ne',hs.ne',hc.ne'] <;> ring
  rw [hval] at hprim
  exact hprim

-- The integrand's only endpoint singularity is t^(-1/2).
private theorem e154_integrable (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    IntervalIntegrable integrand154 volume 0 q := by
  have hnum : ContinuousOn (fun t : ℝ => f t^2*f (t^5)^2) (uIcc 0 q) := by
    intro t ht
    rw [uIcc_of_le h0] at ht
    have ht1 : t < 1 := ht.2.trans_lt h1
    have hf := e154_f_cont t ht.1 ht1
    have hf5 : ContinuousAt (fun y : ℝ => f (y^5)) t :=
      ContinuousAt.comp' (f := fun y : ℝ => y^5) (x := t)
        (e154_f_cont (t^5) (pow_nonneg ht.1 _)
          (pow_lt_one₀ ht.1 ht1 (by decide))) (continuousAt_id.pow 5)
    exact ((hf.pow 2).mul (hf5.pow 2)).continuousWithinAt
  have hp : IntervalIntegrable (fun t : ℝ => t ^ (-(1/2:ℝ))) volume 0 q :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine (hp.continuousOn_mul hnum).congr ?_
  intro t ht
  rw [uIoc_of_le h0] at ht
  dsimp only [integrand154]
  rw [Real.rpow_neg ht.1.le,← Real.sqrt_eq_rpow,div_eq_mul_inv]

private theorem e154_identity (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    c154*(∫ t in 0..q, integrand154 t) = prim154 q := by
  rcases h0.eq_or_lt with h | h
  · rw [← h,e154_prim_zero]
    simp
  · have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (f := prim154) (f' := fun t : ℝ => c154*integrand154 t) h
      (fun t ht => e154_prim_deriv t ⟨ht.1,ht.2.trans h1⟩)
      ((e154_integrable q h.le h1).const_mul c154)
      ((e154_prim_cont 0 le_rfl (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds)
      ((e154_prim_cont q h.le h1).tendsto.mono_left nhdsWithin_le_nhds)
    rw [intervalIntegral.integral_const_mul,e154_prim_zero,sub_zero] at hFTC
    exact hFTC

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartI.Chapter15
open Filter Set intervalIntegral
open scoped Topology
open RNotes.PartI.Chapter01.Entry_1_3_1_Products (U residueProduct U_ne_zero)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitR rrUnitC rrUnitR_cast rrUnitR_pos qPochR_cast F_eq_rrUnitC)
open RNotes.PartI.Chapter02.ProductDerivative
theorem solution (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) volume 0 q ∧
    Real.rpow 5 (3 / 4 : ℝ) * (∫ t in 0..q, ch15F t ^ 2 * ch15F (t ^ 5) ^ 2 / Real.sqrt t) = 2 * ch15Elliptic (1 / ch15Epsilon ^ 5 * Real.rpow 5 (-3 / 2 : ℝ)) (Real.arccos (Real.rpow (ch15Epsilon * ch15U q) (5 / 2 : ℝ))) (Real.pi / 2) := by
  constructor
  · change IntervalIntegrable integrand154 volume 0 q
    exact e154_integrable q hq0 hq1
  · have he : prim154 q =
        2*ch15Elliptic (1/ch15Epsilon^5 * Real.rpow 5 (-3/2 : ℝ))
          (Real.arccos (Real.rpow (ch15Epsilon*ch15U q) (5/2 : ℝ))) (Real.pi/2) := by
      unfold prim154 ch15Elliptic kernel154 angle154
      rw [e154_m_eq,e154_x_eq q hq0 hq1,e154_u_bridge]
    have h := (e154_identity q hq0 hq1).trans he
    exact h
