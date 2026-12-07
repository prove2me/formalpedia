-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_15_7_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T09:12:11.786691+00:00
-- url     : https://prove2.me/submissions/950e2be5-be73-475f-995b-950d29a51d92

import Definitions.hex_54.hex_5d.Def_RamanujanLostNotebook_PartI_ch15_ch15Elliptic
import Definitions.hex_41.hex_d6.Def_RamanujanLostNotebook_PartI_ch15_ch15F
import Definitions.hex_87.hex_ef.Def_RamanujanLostNotebook_PartI_ch15_ch15V15
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_5f.hex_43.Def_RNotes_PartI_Chapter15_Entry_15_7_2
import Definitions.hex_7c.hex_14.Def_RNotes_PartI_Chapter02_EtaRealInversion
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_15_7_1_a`

Title: Order-fifteen incomplete elliptic integral a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 15, Entry 15.7.1, p. 351, eq. (15.7.11).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open MeasureTheory
namespace RamanujanLostNotebook.PartI

/-! The private RR auxiliary lemmas below, through V_deriv, are reproduced
from RNotes/PartI/Chapter15/Entry_15_7_2.lean at the pinned commit. They
are private there; reproducing their proved bodies avoids relying on
unstable mangled declaration names. The public integral theorem is reused. -/

open RNotes RNotes.PartI.Chapter15

open Filter Set MeasureTheory intervalIntegral
open scoped Topology
open RNotes.PartI.Chapter01.Entry_1_3_1_Products (U residueProduct reciprocal_identity U_ne_zero)
open RNotes.PartI.Chapter03.RRThetaBridge (rrUnitR rrUnitC rrUnitR_cast rrUnitR_pos qPochR_cast F_eq_rrUnitC)
open RNotes.PartI.Chapter02.ProductDerivative

noncomputable section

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

private theorem gap_pos {q : ℝ} (hq : domain q) :
    0 < 1-u q-(u q)^2 := by
  rw [gap_eq hq]
  exact div_pos (u_pos hq) (mu_pos hq)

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


-- All the polynomial identities below have exact ring certificates.
private def pH (t : ℝ) : ℝ := 1+t^2
private def pG (t : ℝ) : ℝ := 1-4*t-t^2
private def pJ (t : ℝ) : ℝ := 1+t-t^2
private def pN (t : ℝ) : ℝ := 1-3*t-16*t^2+3*t^3+t^4
private def pD (t : ℝ) : ℝ := t^2+3*t-1
private def pA (t s : ℝ) : ℝ :=
  (s+pD t)-t^4*(s-pD t)-22*t^3
private def pB (t s : ℝ) : ℝ :=
  (s-pD t)^2-t^2*(s+pD t)^2-44*t^3
private def pL (t s : ℝ) : ℝ := 2*s-pH t
private def pR (t s : ℝ) : ℝ := s+2*pH t
private def pF (t v : ℝ) : ℝ := 9*t*pG t*v^2+pN t*v-t*pJ t
private def pFt (t v : ℝ) : ℝ :=
  9*(1-8*t-3*t^2)*v^2+(-3-32*t+9*t^2+4*t^3)*v-(1+2*t-3*t^2)
private def pQ (v : ℝ) : ℝ := 1+10*v+47*v^2+90*v^3+81*v^4

private theorem sq_unique_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a^2=b^2) : a=b := by
  have hh : (a-b)*(a+b)=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (add_pos ha hb).ne')

private theorem core_algebra (t s v p r : ℝ)
    (ht : 0 < t) (hs : 0 < s) (hv : 0 < v)
    (hp : 0 < p) (hr : 0 < r) (hg : 0 < pG t)
    (hc : s^2=(pD t)^2+4*t^2)
    (hpr : p*pR t s=r*pL t s)
    (hpA : 2*t*p^2*v=pA t s)
    (hrB : 4*t*r^2=9*v*pB t s) :
    p=pL t s ∧ r=pR t s ∧ pF t v=0 ∧
      18*t*pG t*v+pN t=pH t*s := by
  have hb : 0 < pR t s := by
    unfold pR pH
    positivity
  have ha : 0 < pL t s := by
    by_contra! hn
    have h1 := mul_pos hp hb
    have h2 := mul_nonpos_of_nonneg_of_nonpos hr.le hn
    linarith only [h1,h2,hpr]
  have hprod : 9*pA t s*pB t s =
      8*t^2*(pL t s)^2*(pR t s)^2 := by
    simp only [pA,pB,pL,pR,pH,pD] at hc ⊢
    linear_combination
      (-32*t^2*s^2+(9*t^6-105*t^4-105*t^2+9)*s+
        9*t^8+27*t^7-22*t^6+87*t^5-422*t^4-87*t^3-22*t^2-27*t+9)*hc
  have hrB' : 4*t*r^2/v=9*pB t s := by
    apply (div_eq_iff hv.ne').2
    linear_combination hrB
  have hsq : (p*r)^2=(pL t s*pR t s)^2 := by
    apply mul_left_cancel₀ (show (8*t^2 : ℝ) ≠ 0 by positivity)
    calc
      _ = (2*t*p^2*v)*(4*t*r^2/v) := by field_simp [hv.ne'] <;> ring
      _ = pA t s*(9*pB t s) := by rw [hpA,hrB']
      _ = _ := by linear_combination hprod
  have hmul := sq_unique_pos (mul_pos hp hr) (mul_pos ha hb) hsq
  have hp2 : p^2=(pL t s)^2 := by
    apply mul_right_cancel₀ hb.ne'
    calc
      _ = p*(r*pL t s) := by linear_combination p*hpr
      _ = _ := by linear_combination (pL t s)*hmul
  have hpa := sq_unique_pos hp ha hp2
  have hrb : r=pR t s := by
    apply mul_right_cancel₀ ha.ne'
    rw [hpa] at hpr
    linear_combination -hpr
  have hlin0 : 9*pG t*pA t s =
      (pH t*s-pN t)*(pL t s)^2 := by
    simp only [pG,pA,pH,pN,pL,pD] at hc ⊢
    linear_combination
      (-4*t^2*s-4*s+8*t^4+12*t^3-56*t^2-12*t+8)*hc
  have hpA' : 2*t*(pL t s)^2*v=pA t s := by rwa [hpa] at hpA
  have hlin : 18*t*pG t*v=pH t*s-pN t := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha.ne')
    linear_combination hlin0+9*pG t*hpA'
  have hnorm : (pH t*s)^2-(pN t)^2=36*t^2*pG t*pJ t := by
    simp only [pH,pN,pG,pJ,pD] at hc ⊢
    linear_combination (t^4+2*t^2+1)*hc
  have hsq' : (18*t*pG t*v+pN t)^2=(pH t*s)^2 := by
    rw [hlin]
    ring
  have hf : pF t v=0 := by
    apply mul_left_cancel₀ (show (36*t*pG t : ℝ) ≠ 0 by positivity)
    unfold pF
    linear_combination hsq'+hnorm
  exact ⟨hpa,hrb,hf,by linarith only [hlin]⟩

private theorem pQ_pos {v : ℝ} (hv : 0 ≤ v) : 0 < pQ v := by
  unfold pQ
  positivity

private theorem pFt_sq (t v : ℝ) (hf : pF t v=0) :
    (pFt t v)^2=(pH t)^2*pQ v := by
  simp only [pF,pFt,pG,pN,pJ,pH,pQ] at hf ⊢
  linear_combination
    (-72*(t+2)*v^2+(16*t^2+24*t-56)*v+8*t-4)*hf

private theorem pFt_neg {t v : ℝ} (ht : 0 < t) (ht1 : t < 1/4)
    (hv : 0 < v) (hf : pF t v=0) : pFt t v < 0 := by
  have ht2 : t^2 < 1 := by
    nlinarith only [mul_pos (show 0 < 1-t by linarith) (show 0 < 1+t by linarith)]
  have hm : 0 < 16-6*t-3*t^2 := by linarith only [ht1,ht2]
  have h1 : 0 < 9*t^2*(4+2*t)*v^2 := by positivity
  have h2 : 0 < (1+t^2*(16-6*t-3*t^2))*v := by positivity
  have h3 : 0 < t^2*(1-2*t) := mul_pos (pow_pos ht _) (by linarith)
  have he : t*pFt t v =
      -(9*t^2*(4+2*t)*v^2)-(1+t^2*(16-6*t-3*t^2))*v-t^2*(1-2*t) := by
    simp only [pF,pFt,pG,pN,pJ] at hf ⊢
    linear_combination hf
  have hh : t*pFt t v < 0 := by linarith only [he,h1,h2,h3]
  by_contra! hn
  exact (not_lt_of_ge (mul_nonneg ht.le hn)) hh

private theorem rootFt {t v : ℝ} (ht : 0 < t) (ht1 : t < 1/4)
    (hv : 0 < v) (hf : pF t v=0) :
    -pFt t v/pH t=Real.sqrt (pQ v) := by
  have hh : 0 < pH t := by unfold pH; positivity
  apply sq_unique_pos (div_pos (neg_pos.mpr (pFt_neg ht ht1 hv hf)) hh)
    (Real.sqrt_pos.2 (pQ_pos hv.le))
  rw [div_pow,Real.sq_sqrt (pQ_pos hv.le).le]
  apply (div_eq_iff (pow_ne_zero 2 hh.ne')).2
  linear_combination pFt_sq t v hf

-- RR variables and the actual Euler products in the chapter statement.
private theorem dom_pow {q : ℝ} (hq : domain q) (n : ℕ) (hn : n ≠ 0) :
    domain (q^n) := ⟨pow_pos hq.1 _,pow_lt_one₀ hq.1.le hq.2 hn⟩

private theorem u_eq_R {q : ℝ} (hq : domain q) :
    u q=RNotes.PartI.Chapter02.R q := by
  rw [u_as, ← U_cast hq, Complex.ofReal_re,
    RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit q hq.1 hq.2]

private theorem quintic {q : ℝ} (hq : domain q) :
    1/(u q)^5-(u q)^5-11=f q^6/(q*f (q^5)^6) := by
  have h := RNotes.PartI.Chapter02.T1RRAnalytic.rr_fifth_real q hq.1 hq.2
  have he (x : ℝ) (hx : domain x) :=
    congrArg Complex.re
      (RNotes.PartI.Chapter02.T1RRAnalytic.E_cast x hx.1 hx.2)
  have h1 := he q hq
  have h5 := he (q^5) (domPow hq)
  simp only [Complex.ofReal_re] at h1 h5
  change _ = f q at h1
  change _ = f (q^5) at h5
  rw [h1,h5, ← u_eq_R hq] at h
  exact h

private def rrT (q : ℝ) : ℝ := u q^2*u (q^3)
private def rrX (q : ℝ) : ℝ := u q^3/u (q^3)
private def rrY (q : ℝ) : ℝ := u q*u (q^3)^3
private def rrS (q : ℝ) : ℝ := rrX q+rrY q
private def rrW (q : ℝ) : ℝ := f q*f (q^3)*f (q^5)*f (q^15)
private def rrV (q : ℝ) : ℝ := q*(f (q^3)*f (q^15)/(f q*f (q^5)))^2
private def rrM (q : ℝ) : ℝ := f (q^3)^5/(q*f (q^15))

private theorem rrT_pos {q : ℝ} (hq : domain q) : 0 < rrT q := by
  unfold rrT
  have := u_pos hq
  have := u_pos (dom_pow hq 3 (by decide))
  positivity

private theorem rrS_pos {q : ℝ} (hq : domain q) : 0 < rrS q := by
  unfold rrS rrX rrY
  have := u_pos hq
  have := u_pos (dom_pow hq 3 (by decide))
  positivity

private theorem rrW_pos {q : ℝ} (hq : domain q) : 0 < rrW q := by
  unfold rrW
  have := f_pos hq
  have := f_pos (dom_pow hq 3 (by decide))
  have := f_pos (domPow hq)
  have := f_pos (dom_pow hq 15 (by decide))
  positivity

private theorem rrV_pos {q : ℝ} (hq : domain q) : 0 < rrV q := by
  unfold rrV
  have := hq.1
  have := f_pos hq
  have := f_pos (dom_pow hq 3 (by decide))
  have := f_pos (domPow hq)
  have := f_pos (dom_pow hq 15 (by decide))
  positivity

private theorem K_pos' {q : ℝ} (hq : domain q) : 0 < K q := by
  unfold K
  exact div_pos (pow_pos (f_pos hq) _) (mul_pos hq.1 (f_pos (domPow hq)))

private theorem M_pos' {q : ℝ} (hq : domain q) : 0 < rrM q := by
  unfold rrM
  exact div_pos (pow_pos (f_pos (dom_pow hq 3 (by decide))) _)
    (mul_pos hq.1 (f_pos (dom_pow hq 15 (by decide))))

private theorem rrT_bound {q : ℝ} (hq : domain q) :
    rrT q < 1/4 ∧ 0 < pG (rrT q) := by
  let g : ℝ := (Real.sqrt 5-1)/2
  have hg0 : 0 < g := by
    have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (1:ℝ) < 5)
    rw [Real.sqrt_one] at h
    dsimp [g]
    linarith
  have hge : g^2+g=1 := by
    dsimp [g]
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hlt (x : ℝ) (hx : domain x) : u x < g := by
    by_contra! hn
    have hp := pow_le_pow_left₀ hg0.le hn 2
    linarith only [gap_pos hx,hge,hn,hp]
  have hq3 := dom_pow hq 3 (by decide)
  have h1 : (u q)^2 < g^2 := by
    nlinarith only [mul_pos (sub_pos.mpr (hlt q hq))
      (add_pos hg0 (u_pos hq))]
  have ht : rrT q < g^3 := by
    unfold rrT
    calc
      _ < g^2*u (q^3) := mul_lt_mul_of_pos_right h1 (u_pos hq3)
      _ < g^2*g := mul_lt_mul_of_pos_left (hlt _ hq3) (pow_pos hg0 _)
      _ = _ := by ring
  have hg3 : g^3=2*g-1 := by linear_combination (g-1)*hge
  have hG : 1-4*g^3-(g^3)^2=0 := by
    rw [hg3]
    linear_combination -4*hge
  have hg4 : g^3 ≤ 1/4 := by nlinarith only [hG,sq_nonneg (g^3)]
  have hdiff := mul_pos (sub_pos.mpr ht) (add_pos (pow_pos hg0 3) (rrT_pos hq))
  constructor
  · exact ht.trans_le hg4
  · unfold pG
    nlinarith only [hG,hdiff,ht]

private theorem cubic_curve {q : ℝ} (hq : domain q) :
    rrY q-rrX q=pD (rrT q) := by
  have hq3 := dom_pow hq 3 (by decide)
  have h := RNotes.PartI.Chapter03.Entry_3_2_11.entry_3_2_11 q hq.1 hq.2
  rw [← u_eq_R hq,← u_eq_R hq3] at h
  unfold rrY rrX pD rrT
  field_simp [(u_pos hq3).ne'] <;> linear_combination h

private theorem cubic_square {q : ℝ} (hq : domain q) :
    (rrS q)^2=(pD (rrT q))^2+4*(rrT q)^2 := by
  have hm : rrX q*rrY q=(rrT q)^2 := by
    unfold rrX rrY rrT
    field_simp [(u_pos (dom_pow hq 3 (by decide))).ne'] <;> ring
  unfold rrS
  calc
    _ = (rrY q-rrX q)^2+4*(rrX q*rrY q) := by ring
    _ = _ := by rw [cubic_curve hq,hm]

private theorem u3_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt (fun x : ℝ => u (x^3)) (3*u (q^3)*rrM q/5) q := by
  have hp : HasDerivAt (fun x : ℝ => x^3) (3*q^2) q := by
    simpa using! (hasDerivAt_id q).pow 3
  have hu : HasDerivAt u (dU (q^3)) (q^3) :=
    u_deriv (dom_pow hq 3 (by decide))
  have hd := hu.comp_of_eq q hp rfl
  change HasDerivAt (fun x : ℝ => u (x^3)) _ q at hd
  refine hd.congr_deriv ?_
  unfold dU K rrM
  rw [show (q^3)^5=q^15 by ring]
  field_simp [hq.1.ne',(f_pos (dom_pow hq 15 (by decide))).ne'] <;> ring

private theorem T_deriv0 {q : ℝ} (hq : domain q) :
    HasDerivAt rrT (rrT q*(2*K q+3*rrM q)/5) q := by
  have hd := ((u_deriv hq).pow 2).mul (u3_deriv hq)
  change HasDerivAt rrT _ q at hd
  refine hd.congr_deriv ?_
  simp [rrT,dU] <;> ring

private theorem X_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt rrX (rrX q*(3*K q-3*rrM q)/5) q := by
  have hn := (u_pos (dom_pow hq 3 (by decide))).ne'
  have hd := ((u_deriv hq).pow 3).div (u3_deriv hq) hn
  change HasDerivAt rrX _ q at hd
  refine hd.congr_deriv ?_
  simp [rrX,dU] <;> field_simp [hn] <;> ring

private theorem Y_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt rrY (rrY q*(K q+9*rrM q)/5) q := by
  have hd := (u_deriv hq).mul ((u3_deriv hq).pow 3)
  change HasDerivAt rrY _ q at hd
  refine hd.congr_deriv ?_
  simp [rrY,dU] <;> ring

private theorem diff_curve {q : ℝ} (hq : domain q) :
    K q*pR (rrT q) (rrS q)=3*rrM q*pL (rrT q) (rrS q) := by
  have hT := T_deriv0 hq
  have hd := (Y_deriv hq).sub (X_deriv hq)
  have hg : HasDerivAt (fun x => pD (rrT x))
      ((2*rrT q+3)*(rrT q*(2*K q+3*rrM q)/5)) q := by
    have hd' := (((hT.pow 2).add (hT.const_mul 3)).sub_const 1)
    change HasDerivAt (fun x => pD (rrT x)) _ q at hd'
    refine hd'.congr_deriv ?_
    norm_num <;> ring
  have he : (fun x => pD (rrT x)) =ᶠ[𝓝 q] (fun x => rrY x-rrX x) := by
    filter_upwards [show ∀ᶠ x in 𝓝 q, domain x from isOpen_Ioo.mem_nhds hq] with x hx
    exact (cubic_curve hx).symm
  have h := (hd.congr_of_eventuallyEq he).unique hg
  have hc := cubic_curve hq
  simp only [pR,pL,pH,rrS,pD] at hc ⊢
  linear_combination -5*h+(2*K q+3*rrM q)*hc

private theorem A_eval {q : ℝ} (hq : domain q) :
    pA (rrT q) (rrS q)=2*(rrT q)^3*(f q^6/(q*f (q^5)^6)) := by
  have hc := cubic_curve hq
  have hx : rrS q-pD (rrT q)=2*rrX q := by unfold rrS; linarith only [hc]
  have hy : rrS q+pD (rrT q)=2*rrY q := by unfold rrS; linarith only [hc]
  rw [← quintic hq]
  unfold pA
  rw [hx,hy]
  unfold rrT rrX rrY
  field_simp [(u_pos hq).ne',(u_pos (dom_pow hq 3 (by decide))).ne'] <;> ring

private theorem B_eval {q : ℝ} (hq : domain q) :
    pB (rrT q) (rrS q)=4*(rrT q)^3*(f (q^3)^6/(q^3*f (q^15)^6)) := by
  have hc := cubic_curve hq
  have hx : rrS q-pD (rrT q)=2*rrX q := by unfold rrS; linarith only [hc]
  have hy : rrS q+pD (rrT q)=2*rrY q := by unfold rrS; linarith only [hc]
  have h := quintic (dom_pow hq 3 (by decide))
  rw [show (q^3)^5=q^15 by ring] at h
  rw [← h]
  unfold pB
  rw [hx,hy]
  unfold rrT rrX rrY
  field_simp [(u_pos hq).ne',(u_pos (dom_pow hq 3 (by decide))).ne'] <;> ring

private theorem rr_data {q : ℝ} (hq : domain q) :
    HasDerivAt rrT (rrW q*rrS q) q ∧ pF (rrT q) (rrV q)=0 ∧
    18*rrT q*pG (rrT q)*rrV q+pN (rrT q)=pH (rrT q)*rrS q := by
  let t := rrT q
  let s := rrS q
  let v := rrV q
  let p := t*K q/rrW q
  let r := 3*t*rrM q/rrW q
  have ht : 0 < t := rrT_pos hq
  have hs : 0 < s := rrS_pos hq
  have hv : 0 < v := rrV_pos hq
  have hw := rrW_pos hq
  have hp : 0 < p := div_pos (mul_pos ht (K_pos' hq)) hw
  have hr : 0 < r := div_pos (mul_pos (mul_pos (by norm_num) ht) (M_pos' hq)) hw
  have h1 : p*pR t s=r*pL t s := by
    have he := diff_curve hq
    change K q*pR t s=3*rrM q*pL t s at he
    dsimp only [p,r]
    calc
      _ = (t/rrW q)*(K q*pR t s) := by ring
      _ = (t/rrW q)*(3*rrM q*pL t s) := by rw [he]
      _ = _ := by ring
  have hf0 := (f_pos hq).ne'
  have hf3 := (f_pos (dom_pow hq 3 (by decide))).ne'
  have hf5 := (f_pos (domPow hq)).ne'
  have hf15 := (f_pos (dom_pow hq 15 (by decide))).ne'
  have hpA : 2*t*p^2*v=pA t s := by
    have he := A_eval hq
    change pA t s=2*t^3*(f q^6/(q*f (q^5)^6)) at he
    rw [he]
    dsimp only [p,v,rrV,K,rrW]
    field_simp [hq.1.ne',hf0,hf3,hf5,hf15] <;> ring
  have hrB : 4*t*r^2=9*v*pB t s := by
    have he := B_eval hq
    change pB t s=4*t^3*(f (q^3)^6/(q^3*f (q^15)^6)) at he
    rw [he]
    dsimp only [r,v,rrV,rrM,rrW]
    field_simp [hq.1.ne',hf0,hf3,hf5,hf15] <;> ring
  obtain ⟨hpa,hrb,hf,hl⟩ := core_algebra t s v p r ht hs hv hp hr
    (rrT_bound hq).2 (cubic_square hq) h1 hpA hrB
  have hpk : t*K q=pL t s*rrW q := (div_eq_iff hw.ne').mp hpa
  have hrm : 3*t*rrM q=pR t s*rrW q := (div_eq_iff hw.ne').mp hrb
  have hval : t*(2*K q+3*rrM q)/5=rrW q*s := by
    simp only [pL,pR] at hpk hrm
    linear_combination (2/5:ℝ)*hpk+(1/5:ℝ)*hrm
  have hd := T_deriv0 hq
  change HasDerivAt rrT (t*(2*K q+3*rrM q)/5) q at hd
  rw [hval] at hd
  exact ⟨hd,hf,hl⟩

-- Euler differentiability on the closed left endpoint as well.
private theorem f_diff {q : ℝ} (hq : |q| < 1) : DifferentiableAt ℝ f q := by
  have hd := hasDerivAt_movingProduct 1 1 (by decide) (by decide)
    (q := (q:ℂ)) (by simpa [Complex.norm_real,Real.norm_eq_abs] using hq)
  have hh : HasDerivAt f
      (-movingProduct 1 1 (q:ℂ)*movingLambertSum 1 1 (q:ℂ)).re q := by
    simpa only [movingProduct,pow_one,f] using! hd.real_of_complex
  exact hh.differentiableAt

private theorem f_zero : f 0=1 := by
  have h := congrArg Complex.re (movingProduct_zero 1 1 (by decide))
  simpa only [movingProduct,pow_one,Complex.ofReal_zero,Complex.one_re,f] using h

private theorem f_nonnegDomain_pos {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 0 < f q := by
  rcases eq_or_lt_of_le h0 with h|h
  · rw [← h,f_zero]; norm_num
  · exact f_pos ⟨h,h1⟩

private theorem f_pow_diff {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1)
    (n : ℕ) (hn : n ≠ 0) : DifferentiableAt ℝ (fun x : ℝ => f (x^n)) q := by
  have hd : |q^n| < 1 := by rw [abs_of_nonneg (pow_nonneg h0 _)]; exact pow_lt_one₀ h0 h1 hn
  exact (f_diff hd).comp q (differentiableAt_id.pow n)

private theorem V_diff {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : DifferentiableAt ℝ rrV q := by
  have h1' := f_diff (q := q) (by simpa [abs_of_nonneg h0] using h1)
  have h3 := f_pow_diff h0 h1 3 (by decide)
  have h5 := f_pow_diff h0 h1 5 (by decide)
  have h15 := f_pow_diff h0 h1 15 (by decide)
  have hn := mul_ne_zero (f_nonnegDomain_pos h0 h1).ne'
    (f_nonnegDomain_pos (pow_nonneg h0 5) (pow_lt_one₀ h0 h1 (by decide))).ne'
  exact differentiableAt_id.mul (((h3.mul h15).div (h1'.mul h5) hn).pow 2)

private theorem W_cont {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : ContinuousAt rrW q := by
  have h1' := (f_diff (q := q) (by simpa [abs_of_nonneg h0] using h1)).continuousAt
  have h3 := (f_pow_diff h0 h1 3 (by decide)).continuousAt
  have h5 := (f_pow_diff h0 h1 5 (by decide)).continuousAt
  have h15 := (f_pow_diff h0 h1 15 (by decide)).continuousAt
  exact ((h1'.mul h3).mul h5).mul h15

private theorem G_deriv (t : ℝ) : HasDerivAt pG (-4-2*t) t := by
  have hi := hasDerivAt_id t
  have hd := (((hasDerivAt_const t (1:ℝ)).sub (hi.const_mul 4)).sub (hi.pow 2))
  change HasDerivAt pG _ t at hd
  refine hd.congr_deriv ?_
  norm_num [id_eq] <;> ring

private theorem J_deriv (t : ℝ) : HasDerivAt pJ (1-2*t) t := by
  have hi := hasDerivAt_id t
  have hd := (((hasDerivAt_const t (1:ℝ)).add hi).sub (hi.pow 2))
  change HasDerivAt pJ _ t at hd
  refine hd.congr_deriv ?_
  norm_num [id_eq] <;> ring

private theorem N_deriv (t : ℝ) :
    HasDerivAt pN (-3-32*t+9*t^2+4*t^3) t := by
  have hi := hasDerivAt_id t
  have hd := (((((hasDerivAt_const t (1:ℝ)).sub (hi.const_mul 3)).sub
      ((hi.pow 2).const_mul 16)).add ((hi.pow 3).const_mul 3)).add (hi.pow 4))
  change HasDerivAt pN _ t at hd
  refine hd.congr_deriv ?_
  norm_num [id_eq] <;> ring

private theorem F_deriv {q : ℝ} {T V : ℝ → ℝ} {a b : ℝ}
    (ht : HasDerivAt T a q) (hv : HasDerivAt V b q) :
    HasDerivAt (fun x => pF (T x) (V x))
      (pFt (T q) (V q)*a+(18*T q*pG (T q)*V q+pN (T q))*b) q := by
  have hg := (G_deriv (T q)).comp q ht
  have hn := (N_deriv (T q)).comp q ht
  have hj := (J_deriv (T q)).comp q ht
  have hd := ((((ht.mul hg).mul (hv.pow 2)).const_mul 9).add (hn.mul hv)).sub (ht.mul hj)
  have hfun :
      ((fun y : ℝ => 9 * (T * (pG ∘ T) * V ^ 2) y) +
        (pN ∘ T) * V - T * (pJ ∘ T)) =
        (fun x => pF (T x) (V x)) := by
    funext x
    change 9 * (T x * pG (T x) * V x ^ 2) +
      pN (T x) * V x - T x * pJ (T x) = pF (T x) (V x)
    unfold pF
    ring
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  simp [pF,pFt,pG,pJ,Function.comp_def] <;> ring

private theorem V_deriv {q : ℝ} (hq : domain q) :
    HasDerivAt rrV (rrW q*Real.sqrt (pQ (rrV q))) q := by
  obtain ⟨ht,hf,hl⟩ := rr_data hq
  have hv := (V_diff hq.1.le hq.2).hasDerivAt
  have hd := F_deriv ht hv
  have he : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 q] (fun x => pF (rrT x) (rrV x)) := by
    filter_upwards [show ∀ᶠ x in 𝓝 q, domain x from isOpen_Ioo.mem_nhds hq] with x hx
    exact (rr_data hx).2.1.symm
  have hz := (hd.congr_of_eventuallyEq he).unique (hasDerivAt_const q (0:ℝ))
  rw [hl] at hz
  have hs := rrS_pos hq
  have hh : 0 < pH (rrT q) := by unfold pH; positivity
  have hfac : rrS q*(pH (rrT q)*deriv rrV q+rrW q*pFt (rrT q) (rrV q))=0 := by
    linear_combination hz
  have hzero := (mul_eq_zero.mp hfac).resolve_left hs.ne'
  have hval : deriv rrV q=rrW q*(-pFt (rrT q) (rrV q)/pH (rrT q)) := by
    field_simp [hh.ne'] <;> linear_combination hzero
  rw [rootFt (rrT_pos hq) (rrT_bound hq).1 (rrV_pos hq) hf] at hval
  rw [hval] at hv
  exact hv


/-! ## Change of quotient from the already proved order-fifteen formula. -/

private def firstV (q : ℝ) : ℝ :=
  q*(f q*f (q^15)/(f (q^3)*f (q^5)))^3

private theorem f_platform_1571 : ch15F = f := rfl

private theorem firstV_platform (q : ℝ) : ch15V15 q = firstV q := rfl

private theorem firstV_pos {q : ℝ} (hq : domain q) : 0 < firstV q := by
  unfold firstV
  exact mul_pos hq.1 (pow_pos
    (div_pos (mul_pos (f_pos hq) (f_pos (dom_pow hq 15 (by decide))))
      (mul_pos (f_pos (dom_pow hq 3 (by decide))) (f_pos (domPow hq)))) 3)

/-- The quotient relation is the consequence of the cubic RR curve and the
linear identity for rrV, not an additional modular-equation assumption. -/
private theorem quotient_algebra_1571 (t s w v : ℝ)
    (ht : 0 < t) (hs : 0 < s) (hg : 0 < pG t)
    (hc : s^2=(pD t)^2+4*t^2)
    (hl : 18*t*pG t*w+pN t=pH t*s)
    (hv : v*pR t s=3*w*pL t s) :
    v*(1+5*w+9*w^2)=w*(1-v^2) := by
  let k : ℝ := 18*t*pG t
  have hk : k ≠ 0 := by
    exact (mul_pos (mul_pos (by norm_num : (0:ℝ) < 18) ht) hg).ne'
  have hr : 0 < pR t s := by
    unfold pR pH
    positivity
  have hz : k*w=pH t*s-pN t := by
    dsimp only [k]
    linarith only [hl]
  have hpoly :
      9*pL t s*(s+pH t)*(pH t*s-pN t)^2 +
        3*pL t s*pR t s*k*(pH t*s-pN t) +
        pR t s*(s-pH t)*k^2 = 0 := by
    dsimp only [k]
    simp only [pL,pR,pH,pG,pN,pD] at hc ⊢
    linear_combination
      ((9-108*t+468*t^2-108*t^3+918*t^4+108*t^5+468*t^6+108*t^7+9*t^8)
        +(-27+216*t+135*t^2+135*t^4-216*t^5-27*t^6)*s
        +(18+36*t^2+18*t^4)*s^2)*hc
  have hQ' : k^2*(9*w^2*pL t s*(s+pH t)+
      3*w*pL t s*pR t s+pR t s*(s-pH t))=0 := by
    calc
      _ = 9*pL t s*(s+pH t)*(pH t*s-pN t)^2 +
          3*pL t s*pR t s*k*(pH t*s-pN t) +
          pR t s*(s-pH t)*k^2 := by
        rw [← hz]
        ring
      _ = 0 := hpoly
  have hQ := (mul_eq_zero.mp hQ').resolve_left (pow_ne_zero 2 hk)
  have hve : v=3*w*pL t s/pR t s := (eq_div_iff hr.ne').2 hv
  have hprod :
      (v*(1+5*w+9*w^2)-w*(1-v^2))*(pR t s)^2=0 := by
    calc
      _ = 5*w*(9*w^2*pL t s*(s+pH t)+
          3*w*pL t s*pR t s+pR t s*(s-pH t)) := by
        rw [hve]
        field_simp [hr.ne'] <;> simp only [pL,pR] <;> ring
      _ = 0 := by rw [hQ, mul_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right
    (pow_ne_zero 2 hr.ne'))

private theorem quotient_relation_1571 {q : ℝ} (hq : domain q) :
    firstV q*(1+5*rrV q+9*(rrV q)^2)=rrV q*(1-(firstV q)^2) := by
  have hf0 := (f_pos hq).ne'
  have hf3 := (f_pos (dom_pow hq 3 (by decide))).ne'
  have hf5 := (f_pos (domPow hq)).ne'
  have hf15 := (f_pos (dom_pow hq 15 (by decide))).ne'
  have he : firstV q*rrM q=rrV q*K q := by
    unfold firstV rrM rrV K
    field_simp [hq.1.ne',hf0,hf3,hf5,hf15] <;> ring
  have hv : firstV q*pR (rrT q) (rrS q)=
      3*rrV q*pL (rrT q) (rrS q) := by
    apply mul_right_cancel₀ (M_pos' hq).ne'
    calc
      _ = (firstV q*rrM q)*pR (rrT q) (rrS q) := by ring
      _ = rrV q*(K q*pR (rrT q) (rrS q)) := by rw [he]; ring
      _ = _ := by rw [diff_curve hq]; ring
  exact quotient_algebra_1571 (rrT q) (rrS q) (rrV q) (firstV q)
    (rrT_pos hq) (rrS_pos hq) (rrT_bound hq).2 (cubic_square hq)
    (rr_data hq).2.2 hv

private theorem rrV_strictMono_1571 : StrictMonoOn rrV (Ioo (0:ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (0:ℝ) 1)
  · intro x hx
    exact (V_diff hx.1.le hx.2).continuousAt.continuousWithinAt
  · intro x hx
    have hxI : x ∈ Ioo (0:ℝ) 1 :=
      (interior_subset : interior (Ioo (0:ℝ) 1) ⊆ Ioo (0:ℝ) 1) hx
    have hx' : domain x := ⟨hxI.1, hxI.2⟩
    rw [(V_deriv hx').deriv]
    exact mul_pos (rrW_pos hx')
      (Real.sqrt_pos.2 (pQ_pos (rrV_pos hx').le))

/-! ## The exact cutoff: eta inversion on the positive imaginary axis. -/

private def nome1571 (a : ℝ) : ℝ := Real.exp (-2*Real.pi*a)

private def phase1571 (a : ℝ) : ℝ := Real.exp (-Real.pi*a/12)

private def eta1571 (a : ℝ) : ℝ := phase1571 a*f (nome1571 a)

private theorem nome1571_domain {a : ℝ} (ha : 0 < a) : domain (nome1571 a) := by
  refine ⟨Real.exp_pos _, ?_⟩
  unfold nome1571
  apply Real.exp_lt_one_iff.mpr
  nlinarith only [mul_pos Real.pi_pos ha]

private theorem nome1571_nat (a : ℝ) (n : ℕ) :
    nome1571 ((n:ℝ)*a)=(nome1571 a)^n := by
  unfold nome1571
  rw [← Real.exp_nat_mul]
  congr 1 <;> ring

private theorem phase1571_nat (a : ℝ) (n : ℕ) :
    phase1571 ((n:ℝ)*a)=(phase1571 a)^n := by
  unfold phase1571
  rw [← Real.exp_nat_mul]
  congr 1 <;> ring

private theorem eta1571_nat (a : ℝ) (n : ℕ) :
    eta1571 ((n:ℝ)*a)=(phase1571 a)^n*f ((nome1571 a)^n) := by
  unfold eta1571
  rw [phase1571_nat,nome1571_nat]

open RNotes.PartIII.Chapter06

private theorem eta1571_cast (a : ℝ) (ha : 0 < a) :
    ModularForm.eta ((a:ℂ)*Complex.I)=(eta1571 a:ℂ) := by
  have hdom := nome1571_domain ha
  have habs : |nome1571 a| < 1 := by
    simpa only [abs_of_pos hdom.1] using hdom.2
  have hqarg : 2*(Real.pi:ℂ)*Complex.I*((a:ℂ)*Complex.I) =
      ((-2*Real.pi*a:ℝ):ℂ) := by
    calc
      _ = 2*(Real.pi:ℂ)*(a:ℂ)*(Complex.I*Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast <;> ring
  have hparg : (Real.pi:ℂ)*Complex.I*((a:ℂ)*Complex.I)/12 =
      ((-Real.pi*a/12:ℝ):ℂ) := by
    calc
      _ = (Real.pi:ℂ)*(a:ℂ)*(Complex.I*Complex.I)/12 := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast <;> ring
  have hq : EtaProductPhase.q ((a:ℂ)*Complex.I)=(nome1571 a:ℂ) := by
    unfold EtaProductPhase.q nome1571
    rw [hqarg,← Complex.ofReal_exp]
  have hp : Complex.exp ((Real.pi:ℂ)*Complex.I*((a:ℂ)*Complex.I)/12) =
      (phase1571 a:ℂ) := by
    unfold phase1571
    rw [hparg,← Complex.ofReal_exp]
  have he := qPochR_cast (nome1571 a) (nome1571 a) habs
  change (RNotes.PartI.Chapter02.qPochR (nome1571 a) (nome1571 a):ℂ) =
    qPochhammerInfinity (nome1571 a:ℂ) (nome1571 a:ℂ) at he
  have hf : (f (nome1571 a):ℂ)=
      (RNotes.PartI.Chapter02.qPochR (nome1571 a) (nome1571 a):ℂ) := by
    rw [f_cast hdom,← he]
  rw [EtaSTTransform.eta_eq_etaProduct,EtaProductPhase.etaProduct,hp,hq,
    RNotes.PartI.Chapter02.EtaRealInversion.eulerProduct_ofReal _ habs,← hf,
    eta1571,Complex.ofReal_mul]

/-- Squaring uses the established eta S multiplier, with no choice of a
complex square-root branch in the subsequent real calculation. -/
private theorem eta1571_inv_sq (a : ℝ) (ha : 0 < a) :
    (eta1571 (1/a))^2=a*(eta1571 a)^2 := by
  have haC : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hinv : -1/((a:ℂ)*Complex.I)=((1/a:ℝ):ℂ)*Complex.I := by
    push_cast
    apply (div_eq_iff (mul_ne_zero haC Complex.I_ne_zero)).2
    calc
      (-1:ℂ)=Complex.I*Complex.I := Complex.I_mul_I.symm
      _ = (1/(a:ℂ)*Complex.I)*((a:ℂ)*Complex.I) := by
        field_simp [haC] <;> ring
  have hi : -Complex.I*((a:ℂ)*Complex.I)=(a:ℂ) := by
    calc
      _ = -(a:ℂ)*(Complex.I*Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hz : (a:ℂ)*Complex.I ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < ((a:ℂ)*Complex.I).im
    simpa [Complex.mul_im] using ha
  have he := EtaSTTransform.eta_S hz
  change ModularForm.eta (-1/((a:ℂ)*Complex.I)) =
    EtaSPhase.sFactor ((a:ℂ)*Complex.I)*ModularForm.eta ((a:ℂ)*Complex.I) at he
  have h2 := congrArg (fun z : ℂ => z^2) he
  change ModularForm.eta (-1/((a:ℂ)*Complex.I))^2 =
    (EtaSPhase.sFactor ((a:ℂ)*Complex.I)*ModularForm.eta ((a:ℂ)*Complex.I))^2 at h2
  rw [hinv,mul_pow,EtaSPhase.sFactor_sq,hi,
    eta1571_cast (1/a) (one_div_pos.mpr ha),eta1571_cast a ha] at h2
  exact_mod_cast h2

private theorem fixed_domain_1571 :
    domain (Real.exp (-2*Real.pi/Real.sqrt 15)) := by
  have hs : 0 < Real.sqrt (15:ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr ?_⟩
  exact div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hs

private theorem rrV_fixed_1571 :
    rrV (Real.exp (-2*Real.pi/Real.sqrt 15))=1/3 := by
  let a : ℝ := 1/Real.sqrt 15
  let q : ℝ := nome1571 a
  let B : ℝ := phase1571 a
  have hs : 0 < Real.sqrt (15:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt (15:ℝ))^2=15 := Real.sq_sqrt (by norm_num)
  have ha : 0 < a := one_div_pos.mpr hs
  have ha2 : 15*a*a=1 := by
    dsimp only [a]
    field_simp [hs.ne'] <;> nlinarith only [hs2]
  have hqeq : q=Real.exp (-2*Real.pi/Real.sqrt 15) := by
    dsimp only [q,nome1571,a]
    congr 1 <;> ring
  rw [← hqeq]
  have hdom : domain q := nome1571_domain ha
  have hB0 : B ≠ 0 := (Real.exp_pos _).ne'
  have hBq : B^24=q := by
    dsimp only [B,q,phase1571,nome1571]
    rw [← Real.exp_nat_mul]
    congr 1 <;> push_cast <;> ring
  have h15 : 1/(15*a)=a := by
    apply (div_eq_iff (mul_ne_zero (by norm_num : (15:ℝ) ≠ 0) ha.ne')).2
    nlinarith only [ha2]
  have h5 : 1/(5*a)=3*a := by
    apply (div_eq_iff (mul_ne_zero (by norm_num : (5:ℝ) ≠ 0) ha.ne')).2
    nlinarith only [ha2]
  have he15 : eta1571 (15*a)=B^15*f (q^15) := by
    simpa only [Nat.cast_ofNat] using eta1571_nat a 15
  have he5 : eta1571 (5*a)=B^5*f (q^5) := by
    simpa only [Nat.cast_ofNat] using eta1571_nat a 5
  have he3 : eta1571 (3*a)=B^3*f (q^3) := by
    simpa only [Nat.cast_ofNat] using eta1571_nat a 3
  have h1 := eta1571_inv_sq (15*a) (mul_pos (by norm_num) ha)
  rw [h15,he15] at h1
  change (B*f q)^2=(15*a)*(B^15*f (q^15))^2 at h1
  have h3 := eta1571_inv_sq (5*a) (mul_pos (by norm_num) ha)
  rw [h5,he3,he5] at h3
  have hF1 : f q^2=15*a*B^28*f (q^15)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hB0)
    calc
      _ = (B*f q)^2 := by ring
      _ = (15*a)*(B^15*f (q^15))^2 := h1
      _ = _ := by ring
  have hF3 : f (q^3)^2=5*a*B^4*f (q^5)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hB0)
    calc
      _ = (B^3*f (q^3))^2 := by ring
      _ = (5*a)*(B^5*f (q^5))^2 := h3
      _ = _ := by ring
  have hprod : 3*(q*f (q^3)^2*f (q^15)^2)=f q^2*f (q^5)^2 := by
    calc
      _ = 3*(B^24*f (q^3)^2*f (q^15)^2) := by rw [hBq]
      _ = _ := by rw [hF1,hF3]; ring
  have hf1 := (f_pos hdom).ne'
  have hf5 := (f_pos (domPow hdom)).ne'
  calc
    rrV q = (q*f (q^3)^2*f (q^15)^2)/(f q^2*f (q^5)^2) := by
      unfold rrV
      rw [div_pow,mul_pow,mul_pow] <;> ring
    _ = 1/3 := by
      apply (div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hf1) (pow_ne_zero 2 hf5))
        (by norm_num : (3:ℝ) ≠ 0)).2
      linarith only [hprod]

/-! ## The arctangent change of variable. -/

private theorem angle_change_1571 {q : ℝ} (hq : domain q)
    (hcut : q < Real.exp (-2*Real.pi/Real.sqrt 15)) :
    2*Real.arctan (1/Real.sqrt 5*Real.sqrt
      ((1-11*firstV q-(firstV q)^2)/(1+firstV q-(firstV q)^2))) =
    2*Real.arctan ((1-3*rrV q)/(Real.sqrt 5*(1+3*rrV q))) := by
  let v := firstV q
  let w := rrV q
  have hv : 0 < v := firstV_pos hq
  have hw : 0 < w := rrV_pos hq
  have hwlt : w < 1/3 := by
    have hh := rrV_strictMono_1571
      (show q ∈ Ioo (0:ℝ) 1 from hq)
      (show Real.exp (-2*Real.pi/Real.sqrt 15) ∈ Ioo (0:ℝ) 1 from
        fixed_domain_1571) hcut
    rw [rrV_fixed_1571] at hh
    exact hh
  have he : v*(1+5*w+9*w^2)=w*(1-v^2) := quotient_relation_1571 hq
  have hpos : 0 < v*(1+5*w+9*w^2) := by positivity
  have hv2 : 0 < 1-v^2 := by
    by_contra! hn
    have hle := mul_nonpos_of_nonneg_of_nonpos hw.le hn
    linarith only [hpos,hle,he]
  have hden : 0 < 1+v-v^2 := by linarith
  have hd : 0 < 1+3*w := by linarith
  have hn : 0 ≤ 1-3*w := by linarith only [hwlt]
  have hrad : (1-11*v-v^2)/(1+v-v^2)=((1-3*w)/(1+3*w))^2 := by
    rw [div_pow]
    apply (div_eq_div_iff hden.ne' (pow_ne_zero 2 hd.ne')).2
    linear_combination -12*he
  change 2*Real.arctan (1/Real.sqrt 5*Real.sqrt
      ((1-11*v-v^2)/(1+v-v^2))) =
    2*Real.arctan ((1-3*w)/(Real.sqrt 5*(1+3*w)))
  rw [hrad,Real.sqrt_sq (div_nonneg hn hd.le)]
  apply congrArg (fun x : ℝ => 2*Real.arctan x)
  have hs : Real.sqrt (5:ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  field_simp [hs,hd.ne'] <;> ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartI.Chapter15
open Filter Set MeasureTheory intervalIntegral
open scoped Topology
open RNotes.PartI.Chapter01.Entry_1_3_1_Products (U residueProduct reciprocal_identity U_ne_zero)
open RNotes.PartI.Chapter03.RRThetaBridge (rrUnitR rrUnitC rrUnitR_cast rrUnitR_pos qPochR_cast F_eq_rrUnitC)
open RNotes.PartI.Chapter02.ProductDerivative
open RNotes.PartIII.Chapter06
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < Real.exp (-2 * Real.pi / Real.sqrt 15)) :
    IntervalIntegrable (fun t : ℝ => ch15F t * ch15F (t ^ 3) * ch15F (t ^ 5) * ch15F (t ^ 15)) volume 0 q ∧
    1 * (∫ t in 0..q, ch15F t * ch15F (t ^ 3) * ch15F (t ^ 5) * ch15F (t ^ 15)) = (1 / 5 : ℝ) * ch15Elliptic (9 / 25 : ℝ)
      (2 * Real.arctan (1 / Real.sqrt 5 * Real.sqrt ((1 - 11 * ch15V15 q - ch15V15 q ^ 2) /
        (1 + ch15V15 q - ch15V15 q ^ 2)))) (2 * Real.arctan (1 / Real.sqrt 5)) := by
  have hdom : domain q := ⟨hq0,hq1.trans fixed_domain_1571.2⟩
  have hW : ContinuousOn rrW (Icc (0:ℝ) q) := by
    intro x hx
    exact (W_cont hx.1 (hx.2.trans_lt hdom.2)).continuousWithinAt
  have hI : IntervalIntegrable rrW volume 0 q := hW.intervalIntegrable_of_Icc hq0.le
  have h := RNotes.PartI.Chapter15.Entry_15_7_2.entry_15_7_2 q
  change domain q → RNotes.PartI.Chapter15.base15 q =
    (1/5)*E (9/25)
      (2*Real.arctan ((1-3*v15b q)/(Real.sqrt 5*(1+3*v15b q))))
      (2*Real.arctan (1/Real.sqrt 5)) at h
  have hEq := h hdom
  have hv : v15b q=rrV q := by
    unfold v15b rrV
    exact congrArg (fun x : ℝ => q*x)
      (Real.rpow_two (f (q^3)*f (q^15)/(f q*f (q^5))))
  rw [hv,← angle_change_1571 hdom hq1] at hEq
  rw [f_platform_1571]
  refine ⟨hI, ?_⟩
  rw [one_mul,firstV_platform]
  change RNotes.PartI.Chapter15.base15 q =
    (1/5)*E (9/25)
      (2*Real.arctan (1/Real.sqrt 5*Real.sqrt
        ((1-11*firstV q-(firstV q)^2)/(1+firstV q-(firstV q)^2))))
      (2*Real.arctan (1/Real.sqrt 5))
  exact hEq
