-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_10_2_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:12:12.029829+00:00
-- url     : https://prove2.me/submissions/71c9a054-debe-4129-81ea-e42e25627289

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_a1.hex_f0.Def_RNotes_PartI_Chapter02_RRSmallBounds
import Definitions.hex_2e.hex_fa.Def_RNotes_PartI_Chapter03_Entry_3_2_11

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_10_2_p01`

Title: Local Ferrari expression for R(q).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.10.2, p. 45, eq. (1.10.6).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

namespace Entry1102Aux

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAnalytic
open Filter
open scoped Topology

private lemma exp_log_nat (q : ℝ) (hq : 0 < q) (n : ℕ) :
    Complex.exp ((n:ℂ)*(Real.log q:ℂ)) = (q:ℂ)^n := by
  rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hq]

private lemma R_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch1R (Real.log q:ℂ) = (R q:ℂ) := by
  have hroot : Complex.exp ((Real.log q:ℂ)/5) =
      ((q^((1:ℝ)/5):ℝ):ℂ) := by
    rw [Real.rpow_def_of_pos h0, Complex.ofReal_exp]
    push_cast
    congr 1 <;> ring
  have hbase : Complex.exp (Real.log q:ℂ) = (q:ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log h0]
  have h5 : |q^5| < 1 := abs_pow_lt q h0 h1 5 (by decide)
  have he5 : Complex.exp (5*(Real.log q:ℂ)) = (q:ℂ)^5 := by
    simpa using (exp_log_nat q h0 5)
  have he4 : Complex.exp (4*(Real.log q:ℂ)) = (q:ℂ)^4 := by
    simpa using (exp_log_nat q h0 4)
  have he2 : Complex.exp (2*(Real.log q:ℂ)) = (q:ℂ)^2 := by
    simpa using (exp_log_nat q h0 2)
  have he3 : Complex.exp (3*(Real.log q:ℂ)) = (q:ℂ)^3 := by
    simpa using (exp_log_nat q h0 3)
  unfold ch1R
  rw [hroot,hbase,he5,he4,he2,he3]
  rw [R_product q h0 h1]
  unfold unit
  simp only [Complex.ofReal_mul,Complex.ofReal_div]
  rw [poch_cast q (q^5) h5,poch_cast (q^4) (q^5) h5,
    poch_cast (q^2) (q^5) h5,poch_cast (q^3) (q^5) h5]
  simp only [Complex.ofReal_pow]
  unfold qPochInf RNotes.qPochhammerInfinity RNotes.qPochhammerFactor
  ring

private lemma E_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    eulerF (q:ℂ) = (E q:ℂ) := by
  have h := (poch_cast q q (by simpa only [abs_of_pos h0] using h1)).symm
  exact h

private lemma R_upper (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    R q ≤ q^((1:ℝ)/5) := by
  have ht := RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_tendsto_real_H_div_G
    q h0 h1
  have he := R_eq_of_tendsto ht
  rw [← he] at ht
  apply le_of_tendsto_of_tendsto ht tendsto_const_nhds
  filter_upwards [] with n
  unfold rrApprox
  have hb := (RNotes.PartI.Chapter02.RRSmallBounds.tail_bounds q h0 h1 n 0).1
  calc
    _ ≤ q^((1:ℝ)/5)/1 :=
      div_le_div_of_nonneg_left (Real.rpow_nonneg h0.le _) (by norm_num) hb
    _ = _ := div_one _

private lemma eq_sq_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a^2=b^2) : a=b := by
  calc
    a = Real.sqrt (a^2) := (Real.sqrt_sq ha).symm
    _ = Real.sqrt (b^2) := congrArg Real.sqrt h
    _ = b := Real.sqrt_sq hb

private lemma omega_value :
    Complex.exp (2*(Real.pi:ℂ)*Complex.I/3) =
      (-1/2:ℂ)+(Real.sqrt 3:ℂ)/2*Complex.I := by
  have harg : 2*(Real.pi:ℂ)*Complex.I/3 =
      ((2*Real.pi/3:ℝ):ℂ)*Complex.I := by push_cast; ring
  have hc : Real.cos (2*Real.pi/3) = -1/2 := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,
      Real.cos_pi_sub,Real.cos_pi_div_three] <;> ring
  have hs : Real.sin (2*Real.pi/3) = Real.sqrt 3/2 := by
    rw [show 2*Real.pi/3=Real.pi-Real.pi/3 by ring,
      Real.sin_pi_sub,Real.sin_pi_div_three]
  rw [harg]
  calc
    _ = ((-1/2:ℝ):ℂ)+((Real.sqrt 3/2:ℝ):ℂ)*Complex.I := by
      apply Complex.ext
      · simp [Complex.exp_re,Complex.mul_re,Complex.mul_im,hc]
      · simp [Complex.exp_im,Complex.mul_re,Complex.mul_im,hs]
    _ = _ := by push_cast <;> ring

private lemma scaled_root (v rho : ℝ) (w z : ℂ) (hv : 0 < v)
    (hw : 0 < w.re)
    (hs : w^2 = 1-8*(v:ℂ)^5-4*(rho:ℂ)*(v:ℂ)^5*z) :
    ch1SquareRoot (1/(v:ℂ)^6-(8+4*(rho:ℂ)*z)/(v:ℂ)) =
      w/(v:ℂ)^3 := by
  have hvC : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hsq : (w/(v:ℂ)^3)^2 =
      1/(v:ℂ)^6-(8+4*(rho:ℂ)*z)/(v:ℂ) := by
    rw [div_pow,hs]
    field_simp [hvC] <;> ring
  have hre : 0 < (w/(v:ℂ)^3).re := by
    rw [div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_pos hw (inv_pos.mpr (pow_pos hv 3))
  rw [← hsq,ch1SquareRoot,one_div]
  exact Complex.sq_cpow_two_inv hre

/-- A normalized Ferrari calculation with explicit positivity guards. -/
private theorem ferrari (u v rho : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hrho : 0 < rho) (hvsmall : v^5 < 1/100)
    (hdeg : (v-u^3)*(1+u*v^3)=3*u^2*v^2)
    (hdef : rho^3=1/v^5-v^5-11) :
    let omega := Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)
    4*(u:ℂ) = -1/(v:ℂ)^3
      - ch1SquareRoot (1/(v:ℂ)^6-(8+4*(rho:ℂ))/(v:ℂ))
      + ch1SquareRoot (1/(v:ℂ)^6-(8+4*(rho:ℂ)*omega)/(v:ℂ))
      + ch1SquareRoot (1/(v:ℂ)^6-(8+4*(rho:ℂ)*omega^2)/(v:ℂ)) := by
  let t : ℝ := v^5
  let k : ℝ := rho*t
  let A : ℝ := 1-8*t
  let B : ℝ := A+2*k
  let L : ℝ := 1-12*t-8*t^2
  let s : ℝ := Real.sqrt (A-4*k)
  let M : ℝ := Real.sqrt (B^2+12*k^2)
  let x : ℝ := Real.sqrt ((M+B)/2)
  let y : ℝ := Real.sqrt ((M-B)/2)
  let W : ℝ := 1+4*u*v^3
  let omega : ℂ := Complex.exp (2*(Real.pi:ℂ)*Complex.I/3)
  have ht : 0 < t := pow_pos hv _
  have ht1 : t < 1/100 := hvsmall
  have hk : 0 < k := mul_pos hrho ht
  have hk3 : k^3=t^2*(1-11*t-t^2) := by
    dsimp only [k]
    rw [mul_pow,hdef]
    change (1/t-t-11)*t^3=t^2*(1-11*t-t^2)
    field_simp [ht.ne'] <;> ring
  have ht2 : t^2 < (1/100:ℝ)^2 := by
    calc
      t^2 = t*t := pow_two t
      _ < (1/100:ℝ)*t := mul_lt_mul_of_pos_right ht1 ht
      _ < (1/100:ℝ)*(1/100:ℝ) :=
        mul_lt_mul_of_pos_left ht1 (by norm_num)
      _ = (1/100:ℝ)^2 := (pow_two _).symm
  have hklt : k < 1/10 := by
    have hupper : k^3 ≤ t^2 := by
      rw [hk3]
      calc
        _ ≤ t^2*1 := mul_le_mul_of_nonneg_left
          (by nlinarith only [ht,sq_nonneg t]) (sq_nonneg t)
        _ = _ := mul_one _
    by_contra! hn
    have hlow := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/10:ℝ)) hn 3
    norm_num at hlow ht2
    linarith
  have hsa : 0 < A-4*k := by dsimp only [A]; linarith
  have hB : 0 < B := by dsimp only [B,A]; linarith
  have hL : 0 < L := by dsimp only [L]; nlinarith only [ht1,ht2]
  have hs0 : 0 < s := Real.sqrt_pos.2 hsa
  have hs2 : s^2=A-4*k := Real.sq_sqrt hsa.le
  have hM2 : M^2=B^2+12*k^2 := Real.sq_sqrt (by positivity)
  have hMB : B < M := by
    have hh : B^2 < B^2+12*k^2 := by
      have hp : 0 < 12*k^2 := by positivity
      linarith
    have h := Real.sqrt_lt_sqrt (sq_nonneg B) hh
    rw [Real.sqrt_sq hB.le] at h
    exact h
  have hx0 : 0 < x := Real.sqrt_pos.2 (by linarith)
  have hy0 : 0 < y := Real.sqrt_pos.2 (by linarith)
  have hx2 : x^2=(M+B)/2 := Real.sq_sqrt (by linarith)
  have hy2 : y^2=(M-B)/2 := Real.sq_sqrt (by linarith)
  have hdif : x^2-y^2=B := by linarith only [hx2,hy2]
  have hsum : x^2+y^2=M := by linarith only [hx2,hy2]
  have hxy2 : (x*y)^2=3*k^2 := by
    rw [mul_pow,hx2,hy2]
    linear_combination (1/4:ℝ)*hM2
  have h3 : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hxy : x*y=Real.sqrt 3*k := by
    apply eq_sq_pos (mul_pos hx0 hy0).le (by positivity)
    calc
      (x*y)^2 = 3*k^2 := hxy2
      _ = (Real.sqrt 3*k)^2 := by rw [mul_pow (Real.sqrt 3) k 2,h3]
  have hprod2 : (s*(x^2+y^2))^2=L^2 := by
    rw [mul_pow,hs2,hsum,hM2]
    dsimp only [A,B,L]
    linear_combination -64*hk3
  have hprod : s*(x^2+y^2)=L :=
    eq_sq_pos (by positivity) hL.le hprod2
  have hWpoly : W^4-6*A*W^2+8*L*W-3*A^2=0 := by
    dsimp only [W,A,L,t]
    linear_combination -(256*v^9)*hdeg
  have hf : ((W+s)^2-4*x^2)*((W-s)^2+4*y^2)=0 := by
    calc
      _ = W^4-(2*s^2+4*(x^2-y^2))*W^2+
          8*(s*(x^2+y^2))*W+(s^2)^2-4*s^2*(x^2-y^2)-16*(x*y)^2 := by ring
      _ = W^4-6*A*W^2+8*L*W-3*A^2 := by
        rw [hs2,hdif,hprod,hxy2]
        dsimp only [B]
        ring
      _ = 0 := hWpoly
  have hfpos : 0 < (W-s)^2+4*y^2 := by
    have hp : 0 < 4*y^2 := by positivity
    linarith [sq_nonneg (W-s)]
  have hWsq : (W+s)^2=(2*x)^2 := by
    have h := (mul_eq_zero.mp hf).resolve_right hfpos.ne'
    calc
      _ = 4*x^2 := sub_eq_zero.mp h
      _ = _ := by ring
  have hW0 : 0 < W := by dsimp only [W]; positivity
  have hW : W+s=2*x :=
    eq_sq_pos (add_pos hW0 hs0).le (by positivity) hWsq
  have hw : omega=(-1/2:ℂ)+(Real.sqrt 3:ℂ)/2*Complex.I := omega_value
  have h3C : (Real.sqrt 3:ℂ)^2=3 := by exact_mod_cast h3
  have hw2 : omega^2=(-1/2:ℂ)-(Real.sqrt 3:ℂ)/2*Complex.I := by
    rw [hw]
    linear_combination ((Real.sqrt 3:ℂ)^2/4)*Complex.I_sq-(1/4:ℂ)*h3C
  have hsC : (s:ℂ)^2=1-8*(t:ℂ)-4*(k:ℂ) := by
    have h : s^2=1-8*t-4*k := hs2
    exact_mod_cast h
  have hdifC : (x:ℂ)^2-(y:ℂ)^2=1-8*(t:ℂ)+2*(k:ℂ) := by
    have h : x^2-y^2=1-8*t+2*k := hdif
    exact_mod_cast h
  have hxyC : (x:ℂ)*(y:ℂ)=(Real.sqrt 3:ℂ)*(k:ℂ) := by exact_mod_cast hxy
  have hn1 : ((x:ℂ)-(y:ℂ)*Complex.I)^2 =
      1-8*(t:ℂ)-4*(k:ℂ)*omega := by
    rw [hw]
    linear_combination hdifC-2*Complex.I*hxyC+(y:ℂ)^2*Complex.I_sq
  have hn2 : ((x:ℂ)+(y:ℂ)*Complex.I)^2 =
      1-8*(t:ℂ)-4*(k:ℂ)*omega^2 := by
    rw [hw2]
    linear_combination hdifC+2*Complex.I*hxyC+(y:ℂ)^2*Complex.I_sq
  have htC : (t:ℂ)=(v:ℂ)^5 := by simp [t]
  have hkC : (k:ℂ)=(rho:ℂ)*(v:ℂ)^5 := by simp [k,t]
  rw [htC,hkC] at hsC hn1 hn2
  simp only [← mul_assoc] at hsC hn1 hn2
  have h0root := scaled_root v rho (s:ℂ) 1 hv
    (by simpa only [Complex.ofReal_re] using hs0)
    (by simpa only [mul_one] using hsC)
  simp only [mul_one] at h0root
  have h1root := scaled_root v rho ((x:ℂ)-(y:ℂ)*Complex.I) omega hv
    (by simpa [Complex.sub_re,Complex.mul_re,Complex.mul_im] using hx0) hn1
  have h2root := scaled_root v rho ((x:ℂ)+(y:ℂ)*Complex.I) (omega^2) hv
    (by simpa [Complex.add_re,Complex.mul_re,Complex.mul_im] using hx0) hn2
  have hvC : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hlin : 4*(u:ℂ)*(v:ℂ)^3 = -1-(s:ℂ)+2*(x:ℂ) := by
    have hh : 4*u*v^3 = -1-s+2*x := by
      dsimp only [W] at hW
      linarith only [hW]
    exact_mod_cast hh
  change 4*(u:ℂ) = -1/(v:ℂ)^3
      - ch1SquareRoot (1/(v:ℂ)^6-(8+4*(rho:ℂ))/(v:ℂ))
      + ch1SquareRoot (1/(v:ℂ)^6-(8+4*(rho:ℂ)*omega)/(v:ℂ))
      + ch1SquareRoot (1/(v:ℂ)^6-(8+4*(rho:ℂ)*omega^2)/(v:ℂ))
  rw [h0root,h1root,h2root]
  apply mul_right_cancel₀ (pow_ne_zero 3 hvC)
  calc
    _ = -1-(s:ℂ)+2*(x:ℂ) := hlin
    _ = _ := by field_simp [hvC] <;> ring

theorem local_formula (q : ℝ) (h0 : 0 < q) (hq : q < 1/100) :
    let qC : ℂ := q
    let v : ℂ := ch1R (3 * (Real.log q : ℂ))
    let rho : ℂ := eulerF (qC ^ 3) ^ 2 / (qC * eulerF (qC ^ 15) ^ 2)
    let omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
    4 * ch1R (Real.log q : ℂ) =
      -1 / v ^ 3
      - ch1SquareRoot (1 / v ^ 6 - (8 + 4 * rho) / v)
      + ch1SquareRoot (1 / v ^ 6 - (8 + 4 * rho * omega) / v)
      + ch1SquareRoot (1 / v ^ 6 - (8 + 4 * rho * omega ^ 2) / v) := by
  have h1 : q < 1 := by linarith
  have h30 : 0 < q^3 := pow_pos h0 3
  have h31 : q^3 < 1 := pow_lt q h0 h1 3 (by decide)
  have h150 : 0 < q^15 := pow_pos h0 15
  have h151 : q^15 < 1 := pow_lt q h0 h1 15 (by decide)
  let u : ℝ := R q
  let v : ℝ := R (q^3)
  let rho : ℝ := E (q^3)^2/(q*E (q^15)^2)
  have hu : 0 < u := R_pos q h0 h1
  have hv : 0 < v := R_pos (q^3) h30 h31
  have hrho : 0 < rho := by
    dsimp only [rho]
    exact div_pos (pow_pos (E_pos (q^3) h30 h31) 2)
      (mul_pos h0 (pow_pos (E_pos (q^15) h150 h151) 2))
  have hsmall : v^5 < 1/100 := by
    have hb := R_upper (q^3) h30 h31
    have hp := pow_le_pow_left₀ hv.le hb 5
    rw [fifth_root (q^3) h30] at hp
    have hq3 : q^3 ≤ q := by
      calc
        q^3 = q^2*q := by ring
        _ ≤ 1*q := mul_le_mul_of_nonneg_right (pow_le_one₀ h0.le h1.le) h0.le
        _ = q := one_mul _
    exact (hp.trans hq3).trans_lt hq
  have hdeg : (v-u^3)*(1+u*v^3)=3*u^2*v^2 :=
    RNotes.PartI.Chapter03.Entry_3_2_11.entry_3_2_11 q h0 h1
  have hdef : rho^3=1/v^5-v^5-11 := by
    have h := rr_fifth_real (q^3) h30 h31
    rw [show (q^3)^5=q^15 by ring] at h
    calc
      rho^3 = E (q^3)^6/(q^3*E (q^15)^6) := by dsimp only [rho]; ring
      _ = _ := h.symm
  have hvlog : (3:ℂ)*(Real.log q:ℂ) = (Real.log (q^3):ℂ) := by
    rw [Real.log_pow]
    push_cast <;> ring
  have huC : ch1R (Real.log q:ℂ)=(u:ℂ) := R_bridge q h0 h1
  have hvC : ch1R (3*(Real.log q:ℂ))=(v:ℂ) := by
    rw [hvlog]
    exact R_bridge (q^3) h30 h31
  have hrhoC : eulerF ((q:ℂ)^3)^2/((q:ℂ)*eulerF ((q:ℂ)^15)^2)=(rho:ℂ) := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_pow,
      E_bridge (q^3) h30 h31,E_bridge (q^15) h150 h151]
    simp only [rho,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow]
  dsimp only
  rw [huC,hvC,hrhoC]
  exact ferrari u v rho hu hv hrho hsmall hdeg hdef

end Entry1102Aux

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ q : ℝ, 0 < q → q < ε →
      let qC : ℂ := q
      let v : ℂ := ch1R (3 * (Real.log q : ℂ))
      let rho : ℂ := eulerF (qC ^ 3) ^ 2 / (qC * eulerF (qC ^ 15) ^ 2)
      let omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
      4 * ch1R (Real.log q : ℂ) =
        -1 / v ^ 3
        - ch1SquareRoot (1 / v ^ 6 - (8 + 4 * rho) / v)
        + ch1SquareRoot (1 / v ^ 6 - (8 + 4 * rho * omega) / v)
        + ch1SquareRoot (1 / v ^ 6 - (8 + 4 * rho * omega ^ 2) / v) := by
  refine ⟨1/100, by norm_num, by norm_num, ?_⟩
  intro q h0 hq
  exact Entry1102Aux.local_formula q h0 hq