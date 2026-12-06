-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_5_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:02:08.723272+00:00
-- url     : https://prove2.me/submissions/20c1e115-4b85-4ea9-8b21-cff8ab8d6470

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
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_5_1_a`

Title: A second order-five elliptic representation a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.5.1, p. 339, eq. (15.5.1).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartI.Chapter15
open Filter Set intervalIntegral
open scoped Topology
open RNotes.PartI.Chapter01.Entry_1_3_1_Products
  (U residueProduct reciprocal_identity U_ne_zero)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitR rrUnitC rrUnitR_cast rrUnitR_pos qPochR_cast F_eq_rrUnitC)
open RNotes.PartI.Chapter02.ProductDerivative

noncomputable section

-- First-power RR reciprocal identity and differential equation.
-- These private proofs are adapted verbatim from Chapter15/Entry_15_6_3.lean.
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

private theorem root_dom {q : ℝ} (hq : domain q) : domain (q^((1:ℝ)/5)) :=
  ⟨Real.rpow_pos_of_pos hq.1 _, Real.rpow_lt_one hq.1.le hq.2 (by norm_num)⟩

private theorem root_pow {q : ℝ} (hq : domain q) :
    (q^((1:ℝ)/5))^5 = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq.1.le]
  norm_num

private theorem mu_pos {q : ℝ} (hq : domain q) : 0 < mu q := by
  unfold mu
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hq.1 _) (f_pos (domPow hq)))
    (f_pos (root_dom hq))

-- The first-power reciprocal relation, not the fifth-power relation.
private theorem mu_eq {q : ℝ} (hq : domain q) :
    (mu q)⁻¹ = (u q)⁻¹ - 1 - u q := by
  let r : ℝ := q^((1:ℝ)/5)
  have hr : domain r := root_dom hq
  have hr5 : r^5 = q := root_pow hq
  have hr25 : r^25 = q^5 := by
    rw [show (25:ℕ) = 5*5 by decide, pow_mul, hr5]
  have hc := reciprocal_identity (r:ℂ) (disk hr)
  change qPochhammerInfinity (r:ℂ) (r:ℂ) =
    qPochhammerInfinity ((r:ℂ)^25) ((r:ℂ)^25) *
      (1/U ((r:ℂ)^5) - (r:ℂ) - (r:ℂ)^2*U ((r:ℂ)^5)) at hc
  rw [← Complex.ofReal_pow, hr25, ← Complex.ofReal_pow, hr5,
    ← f_cast hr, ← f_cast (domPow hq), ← U_cast hq] at hc
  have he : f r = f (q^5) * (1/rrUnitR q-r-r^2*rrUnitR q) := by
    exact_mod_cast hc
  have hu : u q = r*rrUnitR q := by
    rw [u_as, ← U_cast hq, Complex.ofReal_re]
  have hr0 := hr.1.ne'
  have hf0 := (f_pos hr).ne'
  have hf5 := (f_pos (domPow hq)).ne'
  have hU0 := (rrUnitR_pos q (by simpa [abs_of_pos hq.1] using hq.2)).ne'
  calc
    (mu q)⁻¹ = f r/(r*f (q^5)) := by
      change (r*f (q^5)/f r)⁻¹ = _
      field_simp [hr0,hf0,hf5] <;> ring
    _ = (u q)⁻¹-1-u q := by
      rw [he, hu]
      field_simp [hr0,hf5,hU0] <;> ring

private theorem gap_eq {q : ℝ} (hq : domain q) :
    1-u q-(u q)^2 = u q/mu q := by
  have h := mu_eq hq
  have h' : u q * ((u q)⁻¹ - 1 - u q) = 1-u q-(u q)^2 := by
    field_simp [(u_pos hq).ne'] <;> ring
  rw [← h, ← div_eq_mul_inv] at h'
  exact h'.symm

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

private theorem e155_f_bridge (t : ℝ) : ch15F t = f t := rfl

private theorem e155_u_bridge (t : ℝ) : ch15U t = u t := by
  first
  | rfl
  | simp only [ch15U, u, qPochInf, RNotes.qPochhammerInfinity,
      RNotes.qPochhammerFactor, Complex.ofReal_pow]

-- The closed disk estimates include the zero endpoint.
private theorem e155_f_pos (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    0 < f t := by
  have ha : |t| < 1 := by simpa only [abs_of_nonneg h0] using h1
  have he := congrArg Complex.re (qPochR_cast t t ha)
  have he' : RNotes.PartI.Chapter02.qPochR t t = f t := by
    simpa [f] using he
  rw [← he']
  exact RNotes.PartI.Chapter02.qPochR_pos t t ha ha

private theorem e155_f_cont (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ContinuousAt f t := by
  have hn : ‖(t : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] using h1
  exact (hasDerivAt_fm hn).real_of_complex.continuousAt

private theorem e155_U_cont (z : ℂ) (hz : ‖z‖ < 1) : ContinuousAt U z := by
  change ContinuousAt (fun w : ℂ =>
    movingProduct 1 5 w * movingProduct 4 5 w /
      (movingProduct 2 5 w * movingProduct 3 5 w)) z
  exact ((hasDerivAt_movingProduct 1 5 (by decide) (by decide) hz).continuousAt.mul
    (hasDerivAt_movingProduct 4 5 (by decide) (by decide) hz).continuousAt).div
    ((hasDerivAt_movingProduct 2 5 (by decide) (by decide) hz).continuousAt.mul
      (hasDerivAt_movingProduct 3 5 (by decide) (by decide) hz).continuousAt)
    (mul_ne_zero (movingProduct_ne_zero 2 5 (by decide) (by decide) hz)
      (movingProduct_ne_zero 3 5 (by decide) (by decide) hz))

private theorem e155_u_cont (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ContinuousAt u t := by
  have hn : ‖(t : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] using h1
  have hC : ContinuousAt (fun y : ℝ => U (y : ℂ)) t :=
    ContinuousAt.comp' (f := fun y : ℝ => (y : ℂ)) (x := t)
      (e155_U_cont (t : ℂ) hn) Complex.continuous_ofReal.continuousAt
  have hR : ContinuousAt (fun y : ℝ => (U (y : ℂ)).re) t :=
    ContinuousAt.comp' (f := fun y : ℝ => U (y : ℂ)) (x := t)
      Complex.continuous_re.continuousAt hC
  have hp : ContinuousAt (fun y : ℝ => y ^ ((1 : ℝ)/5)) t :=
    Real.continuousAt_rpow_const t _ (Or.inr (by norm_num))
  have hu : u = (fun y : ℝ => y ^ ((1 : ℝ)/5) * (U (y : ℂ)).re) :=
    funext u_as
  rw [hu]
  exact hp.mul hR

private theorem e155_u_zero : u 0 = 0 := by
  rw [u_as, Real.zero_rpow (by norm_num : (1 : ℝ)/5 ≠ 0), zero_mul]

private def p155 : ℝ := ch15Epsilon
private def C155 : ℝ := Real.rpow 5 (3/4 : ℝ)
private def c155 : ℝ := Real.rpow 5 (-3/4 : ℝ)
private def m155 : ℝ := 1/p155/Real.sqrt 5

private theorem e155_p_pos : 0 < p155 := by
  unfold p155 ch15Epsilon
  positivity

private theorem e155_s5_gt : 1 < Real.sqrt (5 : ℝ) := by
  by_contra! h
  have hsq := mul_le_mul h h (Real.sqrt_nonneg (5:ℝ)) (by norm_num : (0:ℝ) ≤ 1)
  nlinarith only [hsq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem e155_p_gt : 1 < p155 := by
  unfold p155 ch15Epsilon
  linarith only [e155_s5_gt]

private theorem e155_p_poly : p155^2-p155-1=0 := by
  unfold p155 ch15Epsilon
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem e155_ps : p155*Real.sqrt 5=p155^2+1 := by
  unfold p155 ch15Epsilon
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

private theorem e155_C_pos : 0 < C155 :=
  Real.rpow_pos_of_pos (by norm_num) _

private theorem e155_c_inv : c155 = C155⁻¹ := by
  calc
    c155 = (5 : ℝ) ^ (-(3/4 : ℝ)) :=
      congrArg (fun y : ℝ => (5 : ℝ)^y) (by norm_num : (-3/4 : ℝ) = -(3/4))
    _ = C155⁻¹ :=
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5) (3/4)

private theorem e155_C_sq : C155^2 = 5*Real.sqrt 5 := by
  calc
    C155^2 = (5 : ℝ) ^ ((3/4 : ℝ) * ((2 : ℕ) : ℝ)) :=
      (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5) (3/4 : ℝ) 2).symm
    _ = (5 : ℝ) ^ (1+1/2 : ℝ) :=
      congrArg (fun y : ℝ => (5 : ℝ)^y) (by norm_num)
    _ = (5 : ℝ) ^ (1 : ℝ) * (5 : ℝ) ^ (1/2 : ℝ) :=
      Real.rpow_add (by norm_num : (0 : ℝ) < 5) 1 (1/2)
    _ = _ := congrArg₂ (fun a b : ℝ => a*b)
      (Real.rpow_one 5) (Real.sqrt_eq_rpow 5).symm

private theorem e155_m_pos : 0 < m155 := by
  unfold m155
  exact div_pos (one_div_pos.mpr e155_p_pos) (Real.sqrt_pos.2 (by norm_num))

private theorem e155_m_lt : m155 < 1 := by
  have hs : 0 < Real.sqrt (5:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hp1 : 1/p155 < 1 := by
    apply (div_lt_iff₀ e155_p_pos).2
    simpa only [one_mul] using e155_p_gt
  unfold m155
  apply (div_lt_iff₀ hs).2
  rw [one_mul]
  exact hp1.trans e155_s5_gt

private def x155 (t : ℝ) : ℝ := Real.sqrt (p155*u t)
private def angle155 (t : ℝ) : ℝ := Real.arccos (x155 t)
private def kernel155 (v : ℝ) : ℝ := 1/Real.sqrt (1-m155*Real.sin v^2)
private def prim155 (t : ℝ) : ℝ :=
  2*(∫ v in angle155 t..Real.pi/2, kernel155 v)
private def integrand155 (t : ℝ) : ℝ :=
  f t^5/(Real.sqrt (f (Real.rpow t (1/5 : ℝ))*f (t^5)) * Real.rpow t (9/10 : ℝ))

private theorem e155_rad_pos (v : ℝ) : 0 < 1-m155*Real.sin v^2 := by
  have hs : Real.sin v^2 ≤ 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq v,sq_nonneg (Real.cos v)]
  apply sub_pos.mpr
  calc
    m155*Real.sin v^2 ≤ m155*1 := mul_le_mul_of_nonneg_left hs e155_m_pos.le
    _ = m155 := mul_one _
    _ < 1 := e155_m_lt

private theorem e155_kernel_cont : Continuous kernel155 := by
  unfold kernel155
  apply Continuous.div continuous_const
  · fun_prop
  · intro v
    exact (Real.sqrt_pos.2 (e155_rad_pos v)).ne'

private theorem e155_int_deriv (a : ℝ) :
    HasDerivAt (fun v : ℝ => ∫ y in v..Real.pi/2, kernel155 y)
      (-kernel155 a) a := by
  exact intervalIntegral.integral_hasDerivAt_left
    (e155_kernel_cont.intervalIntegrable a (Real.pi/2))
    e155_kernel_cont.stronglyMeasurable.stronglyMeasurableAtFilter
    e155_kernel_cont.continuousAt

private theorem e155_prim_cont (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) :
    ContinuousAt prim155 t := by
  have hx : ContinuousAt x155 t :=
    ((e155_u_cont t h0 h1).const_mul p155).sqrt
  have ha : ContinuousAt angle155 t :=
    ContinuousAt.comp' (f := x155) (x := t) Real.continuous_arccos.continuousAt hx
  have hb : ContinuousAt (fun y : ℝ => ∫ v in angle155 y..Real.pi/2, kernel155 v) t :=
    ContinuousAt.comp' (f := angle155) (x := t)
      (e155_int_deriv (angle155 t)).continuousAt ha
  change ContinuousAt (fun y : ℝ => 2*(∫ v in angle155 y..Real.pi/2, kernel155 v)) t
  exact hb.const_mul 2

private theorem e155_prim_zero : prim155 0 = 0 := by
  simp [prim155,angle155,x155,e155_u_zero,Real.arccos_zero]

-- The first-power reciprocal identity determines the positive branch
-- of both radicals, and the following squared identity fixes the sign.
set_option maxHeartbeats 4000000 in
private theorem e155_prim_deriv (t : ℝ) (h : domain t) :
    HasDerivAt prim155 (c155*integrand155 t) t := by
  let a := f t
  let b := f (t^5)
  let r := t ^ (1/5 : ℝ)
  let a0 := f r
  let z := t ^ (9/10 : ℝ)
  let B := Real.sqrt (a0*b)
  let w := u t
  let x := x155 t
  let d := Real.sqrt (1-x^2)
  let e := Real.sqrt (1-m155*Real.sin (angle155 t)^2)
  have ht := h.1
  have ha : 0 < a := f_pos h
  have hb : 0 < b := f_pos (domPow h)
  have hr : 0 < r := (root_dom h).1
  have ha0 : 0 < a0 := f_pos (root_dom h)
  have hz : 0 < z := Real.rpow_pos_of_pos ht _
  have hB : 0 < B := Real.sqrt_pos.2 (mul_pos ha0 hb)
  have hB2 : B^2=a0*b := Real.sq_sqrt (mul_nonneg ha0.le hb.le)
  have hw : 0 < w := u_pos h
  have hp := e155_p_pos
  have hC := e155_C_pos
  have hs5 : 0 < Real.sqrt (5:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs5sq : (Real.sqrt (5:ℝ))^2=5 := Real.sq_sqrt (by norm_num)
  have hx : 0 < x := Real.sqrt_pos.2 (mul_pos hp hw)
  have hx2 : x^2=p155*w := Real.sq_sqrt (mul_nonneg hp.le hw.le)
  have hgap : 1-w-w^2 = w*(a0/(r*b)) := by
    change 1-u t-(u t)^2 = _
    rw [gap_eq h]
    change w/(r*b/a0)=w*(a0/(r*b))
    field_simp [hr.ne',hb.ne',ha0.ne'] <;> ring
  have hfactor : (1-p155*w)*(p155+w)=p155*(1-w-w^2) := by
    linear_combination -w*e155_p_poly
  have hgap_pos : 0 < 1-w-w^2 := by
    rw [hgap]
    exact mul_pos hw (div_pos ha0 (mul_pos hr hb))
  have hleft : 0 < 1-p155*w := by
    by_contra! hn
    have hnon := mul_nonpos_of_nonpos_of_nonneg hn (add_nonneg hp.le hw.le)
    rw [hfactor] at hnon
    exact (not_lt_of_ge hnon) (mul_pos hp hgap_pos)
  have hdarg : 0 < 1-x^2 := by rw [hx2]; exact hleft
  have hx1 : x < 1 := by
    by_contra! hn
    have hh := mul_le_mul hn hn (by norm_num : (0:ℝ) ≤ 1) hx.le
    nlinarith only [hh,hdarg]
  have hcos : Real.cos (angle155 t)=x := by
    change Real.cos (Real.arccos x)=x
    exact Real.cos_arccos (by linarith : (-1:ℝ) ≤ x) hx1.le
  have hsin : Real.sin (angle155 t)^2=1-x^2 := by
    have hh := Real.sin_sq_add_cos_sq (angle155 t)
    rw [hcos] at hh
    linarith only [hh]
  have hrad : 1-m155*Real.sin (angle155 t)^2=(p155+w)/Real.sqrt 5 := by
    rw [hsin,hx2]
    unfold m155
    calc
      _ = (p155*Real.sqrt 5-(1-p155*w))/(p155*Real.sqrt 5) := by
        field_simp [hp.ne',hs5.ne'] <;> ring
      _ = _ := by
        have hn : p155*Real.sqrt 5-(1-p155*w) = p155*(p155+w) := by
          linear_combination e155_ps
        rw [hn]
        field_simp [hp.ne',hs5.ne'] <;> ring
  have hd : 0 < d := Real.sqrt_pos.2 hdarg
  have he : 0 < e := Real.sqrt_pos.2 (e155_rad_pos _)
  have hd2 : d^2=1-x^2 := Real.sq_sqrt hdarg.le
  have he2 : e^2=(p155+w)/Real.sqrt 5 :=
    (Real.sq_sqrt (e155_rad_pos (angle155 t)).le).trans hrad
  have hprod_sq : (d*e)^2=x^2*a0/(Real.sqrt 5*r*b) := by
    calc
      _ = (1-p155*w)*((p155+w)/Real.sqrt 5) := by
        rw [mul_pow,hd2,he2,hx2]
      _ = p155*(1-w-w^2)/Real.sqrt 5 := by
        rw [← mul_div_assoc,hfactor]
      _ = _ := by
        rw [hgap,hx2]
        field_simp [hs5.ne',hr.ne',hb.ne'] <;> ring
  have hzsq : z^2=t ^ (9/5 : ℝ) := by
    change (t ^ (9/10 : ℝ))^2=_
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le] <;> norm_num
  have hrz : r*z^2=t^2 := by
    rw [hzsq]
    change t^(1/5:ℝ)*t^(9/5:ℝ)=t^2
    calc
      _ = t^((1/5:ℝ)+(9/5:ℝ)) := (Real.rpow_add ht _ _).symm
      _ = _ := by rw [show (1/5:ℝ)+(9/5:ℝ)=2 by norm_num] <;> norm_num
  have hconst : 25/Real.sqrt (5:ℝ)=5*Real.sqrt 5 := by
    apply (div_eq_iff hs5.ne').2
    nlinarith only [hs5sq]
  have hden_sq : (5*t*b*(d*e))^2=(x*C155*B*z)^2 := by
    calc
      _ = 25*t^2*b^2*(x^2*a0/(Real.sqrt 5*r*b)) := by
        rw [mul_pow,mul_pow,mul_pow,hprod_sq] <;> ring
      _ = (25/Real.sqrt 5)*x^2*a0*b*z^2 := by
        rw [← hrz]
        field_simp [hs5.ne',hr.ne',hb.ne'] <;> ring
      _ = x^2*(5*Real.sqrt 5)*(a0*b)*z^2 := by rw [hconst]; ring
      _ = _ := by
        symm
        rw [mul_pow,mul_pow,mul_pow,e155_C_sq,hB2] <;> ring
  have hdenprod : 5*t*b*(d*e)=x*C155*B*z := by
    have hl : 0 ≤ 5*t*b*(d*e) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ht.le) hb.le)
        (mul_nonneg hd.le he.le)
    have hh : 0 ≤ x*C155*B*z :=
      mul_nonneg (mul_nonneg (mul_nonneg hx.le hC.le) hB.le) hz.le
    apply (mul_self_inj_of_nonneg hl hh).mp
    simpa only [pow_two] using hden_sq
  have hud : dU t=w*a^5/(5*t*b) := by
    unfold dU K
    change w*(a^5/(t*b))/5=_
    field_simp [ht.ne',hb.ne'] <;> ring
  have hxd : HasDerivAt x155 (p155*dU t/(2*x)) t :=
    ((u_deriv h).const_mul p155).sqrt (mul_ne_zero hp.ne' hw.ne')
  have had : HasDerivAt angle155 (-(1/d)*(p155*dU t/(2*x))) t := by
    exact (Real.hasDerivAt_arccos (by linarith : x ≠ -1) hx1.ne).comp t hxd
  have hprim := ((e155_int_deriv (angle155 t)).comp t had).const_mul (2:ℝ)
  change HasDerivAt prim155
    (2*(-(1/e)*(-(1/d)*(p155*dU t/(2*x))))) t at hprim
  have hval :
      2*(-(1/e)*(-(1/d)*(p155*dU t/(2*x)))) =
        c155*integrand155 t := by
    change _ = c155*(a^5/(B*z))
    rw [hud]
    have hmul : p155*(w*a^5/(5*t*b))=x^2*a^5/(5*t*b) := by
      rw [hx2]
      ring
    rw [hmul]
    calc
      _ = x*a^5/(5*t*b*(d*e)) := by
        field_simp [hd.ne',he.ne',ht.ne',hb.ne',hx.ne'] <;> ring
      _ = _ := by
        rw [hdenprod,e155_c_inv]
        field_simp [hx.ne',hC.ne',hB.ne',hz.ne'] <;> ring
  rw [hval] at hprim
  exact hprim

-- The bounded continuous numerator divided by the positive continuous
-- Euler radical is multiplied by the integrable singularity t^(-9/10).
private theorem e155_integrable (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    IntervalIntegrable integrand155 volume 0 q := by
  have hnum : ContinuousOn
      (fun t : ℝ => f t^5/Real.sqrt (f (t^(1/5:ℝ))*f (t^5))) (uIcc 0 q) := by
    intro t ht
    rw [uIcc_of_le h0] at ht
    have ht1 : t < 1 := ht.2.trans_lt h1
    have hr0 : 0 ≤ t^(1/5:ℝ) := Real.rpow_nonneg ht.1 _
    have hr1 : t^(1/5:ℝ) < 1 := Real.rpow_lt_one ht.1 ht1 (by norm_num)
    have h50 : 0 ≤ t^5 := pow_nonneg ht.1 _
    have h51 : t^5 < 1 := pow_lt_one₀ ht.1 ht1 (by decide)
    have hf := e155_f_cont t ht.1 ht1
    have hroot : ContinuousAt (fun y : ℝ => y^(1/5:ℝ)) t :=
      Real.continuousAt_rpow_const t _ (Or.inr (by norm_num))
    have hfr : ContinuousAt (fun y : ℝ => f (y^(1/5:ℝ))) t :=
      ContinuousAt.comp' (f := fun y : ℝ => y^(1/5:ℝ)) (x := t)
        (e155_f_cont (t^(1/5:ℝ)) hr0 hr1) hroot
    have hf5 : ContinuousAt (fun y : ℝ => f (y^5)) t :=
      ContinuousAt.comp' (f := fun y : ℝ => y^5) (x := t)
        (e155_f_cont (t^5) h50 h51) (continuousAt_id.pow 5)
    have hden : Real.sqrt (f (t^(1/5:ℝ))*f (t^5)) ≠ 0 :=
      (Real.sqrt_pos.2 (mul_pos (e155_f_pos _ hr0 hr1)
        (e155_f_pos _ h50 h51))).ne'
    exact ((hf.pow 5).div ((hfr.mul hf5).sqrt) hden).continuousWithinAt
  have hp : IntervalIntegrable (fun t : ℝ => t ^ (-(9/10:ℝ))) volume 0 q :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine (hp.continuousOn_mul hnum).congr ?_
  intro t ht
  rw [uIoc_of_le h0] at ht
  change (f t^5/Real.sqrt (f (t^(1/5:ℝ))*f (t^5))) * t^(-(9/10:ℝ)) =
    f t^5/(Real.sqrt (f (t^(1/5:ℝ))*f (t^5))*t^(9/10:ℝ))
  rw [Real.rpow_neg ht.1.le]
  ring

private theorem e155_identity (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    c155*(∫ t in 0..q, integrand155 t) = prim155 q := by
  rcases h0.eq_or_lt with h | h
  · rw [← h,e155_prim_zero]
    simp
  · have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      (f := prim155) (f' := fun t : ℝ => c155*integrand155 t)
      (fa := prim155 0) (fb := prim155 q) h
      (fun t ht => e155_prim_deriv t ⟨ht.1,ht.2.trans h1⟩)
      ((e155_integrable q h.le h1).const_mul c155)
      ((e155_prim_cont 0 le_rfl (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds)
      ((e155_prim_cont q h.le h1).tendsto.mono_left nhdsWithin_le_nhds)
    rw [intervalIntegral.integral_const_mul,e155_prim_zero,sub_zero] at hFTC
    exact hFTC

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartI.Chapter15
open Filter Set intervalIntegral
open scoped Topology
open RNotes.PartI.Chapter01.Entry_1_3_1_Products
  (U residueProduct reciprocal_identity U_ne_zero)
open RNotes.PartI.Chapter03.RRThetaBridge
  (rrUnitR rrUnitC rrUnitR_cast rrUnitR_pos qPochR_cast F_eq_rrUnitC)
open RNotes.PartI.Chapter02.ProductDerivative
theorem solution (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    IntervalIntegrable (fun t : ℝ => ch15F t ^ 5 / (Real.sqrt (ch15F (Real.rpow t (1 / 5 : ℝ)) * ch15F (t ^ 5)) * Real.rpow t (9 / 10 : ℝ))) volume 0 q ∧
    Real.rpow 5 (-3 / 4 : ℝ) * (∫ t in 0..q, ch15F t ^ 5 / (Real.sqrt (ch15F (Real.rpow t (1 / 5 : ℝ)) * ch15F (t ^ 5)) * Real.rpow t (9 / 10 : ℝ))) = 2 * ch15Elliptic (1 / ch15Epsilon / Real.sqrt 5) (Real.arccos (Real.sqrt (ch15Epsilon * ch15U q))) (Real.pi / 2) := by
  constructor
  · change IntervalIntegrable integrand155 volume 0 q
    exact e155_integrable q hq0 hq1
  · have he : prim155 q =
        2*ch15Elliptic (1/ch15Epsilon/Real.sqrt 5)
          (Real.arccos (Real.sqrt (ch15Epsilon*ch15U q))) (Real.pi/2) := by
      unfold prim155 ch15Elliptic kernel155 angle155 x155 m155 p155
      rw [e155_u_bridge]
    have h := (e155_identity q hq0 hq1).trans he
    exact h
