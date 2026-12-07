-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_10_2_p02
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:12:26.229685+00:00
-- url     : https://prove2.me/submissions/a407f1ed-a328-42ec-ae73-66355e815909

import Definitions.hex_46.hex_5b.Def_RamanujanLostNotebook_PartI_ch01_ch1R
import Definitions.hex_e0.hex_07.Def_RamanujanLostNotebook_PartI_ch01_ch1SquareRoot
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_2e.hex_fa.Def_RNotes_PartI_Chapter03_Entry_3_2_11
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_10_2_p02`

Title: Ferrari formula for R(q³).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.10.2, p. 45, eq. (1.10.8).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open scoped ComplexConjugate
open RNotes.PartI.Chapter02

private theorem ferrari_sq (z : ℂ) : ch1SquareRoot z ^ 2 = z := by
  unfold ch1SquareRoot
  rw [one_div]
  exact Complex.cpow_ofNat_inv_pow z 2

private theorem ferrari_exp_nat (q : ℝ) (h0 : 0 < q) (n : ℕ) :
    Complex.exp ((n : ℂ) * (Real.log q : ℂ)) = (q : ℂ) ^ n := by
  rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log h0]

private theorem ferrari_R_cast (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch1R (Real.log q : ℂ) = (R q : ℂ) := by
  have hq : |q| < 1 := by simpa [abs_of_pos h0] using h1
  have hx : Complex.exp (Real.log q : ℂ) = (q : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log h0]
  have h2 : Complex.exp (2 * (Real.log q : ℂ)) = (q : ℂ)^2 := by
    simpa using ferrari_exp_nat q h0 2
  have h3 : Complex.exp (3 * (Real.log q : ℂ)) = (q : ℂ)^3 := by
    simpa using ferrari_exp_nat q h0 3
  have h4 : Complex.exp (4 * (Real.log q : ℂ)) = (q : ℂ)^4 := by
    simpa using ferrari_exp_nat q h0 4
  have h5 : Complex.exp (5 * (Real.log q : ℂ)) = (q : ℂ)^5 := by
    simpa using ferrari_exp_nat q h0 5
  have hr : Complex.exp ((Real.log q : ℂ) / 5) =
      ((q ^ ((1 : ℝ) / 5) : ℝ) : ℂ) := by
    rw [Real.rpow_def_of_pos h0, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit q h0 h1,
    Complex.ofReal_mul,
    RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast q hq]
  unfold ch1R RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC
  rw [hr, hx, h2, h3, h4, h5]
  rw [mul_div_assoc] <;> rfl

/-- Ferrari's algebra with the principal square roots. The conjugate pair
    selects the unique positive real solution of the quartic. -/
private theorem ferrari_positive (u v r : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hr : 0 < r)
    (hEta : u^5 * (r^3 + u^5 + 11) = 1)
    (hDeg : (v-u^3)*(1+u*v^3) = 3*u^2*v^2) :
    let w := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)
    4 * (v : ℂ) = (u : ℂ)^3 -
      ch1SquareRoot ((u : ℂ)^6 + (u : ℂ)*(8+4*(r : ℂ))) +
      ch1SquareRoot ((u : ℂ)^6 + (u : ℂ)*(8+4*(r : ℂ)*w)) +
      ch1SquareRoot ((u : ℂ)^6 + (u : ℂ)*(8+4*(r : ℂ)*w^2)) := by
  dsimp only
  let U : ℂ := u
  let V : ℂ := v
  let P : ℂ := r
  let z : ℂ := 2 * (Real.pi : ℂ) * Complex.I / 3
  let w : ℂ := Complex.exp z
  let d : ℂ := U^6 + 8*U
  let e : ℂ := 4*U*P
  let D : ℝ := u^6 + 8*u
  let E : ℝ := 4*u*r
  let A : ℂ := U^6 + U*(8+4*P)
  let B : ℂ := U^6 + U*(8+4*P*w)
  let C : ℂ := U^6 + U*(8+4*P*w^2)
  let a : ℂ := ch1SquareRoot A
  let b : ℂ := ch1SquareRoot B
  let c : ℂ := ch1SquareRoot C
  let alpha : ℝ := Real.sqrt (D+E)
  let K : ℂ := 8-12*U^5-U^10
  let k : ℝ := 8-12*u^5-u^10
  let y : ℂ := 4*V-U^3
  have hU : U ≠ 0 := by
    dsimp [U]
    exact_mod_cast hu.ne'
  have hd : d = (D : ℂ) := by simp [d, D, U]
  have he : e = (E : ℂ) := by simp [e, E, U, P]
  have hA : A = d+e := by dsimp [A,d,e]; ring
  have hB : B = d+e*w := by dsimp [B,d,e]; ring
  have hC : C = d+e*w^2 := by dsimp [C,d,e]; ring
  have hK : K = (k : ℂ) := by simp [K,k,U]
  have hy : y = ((4*v-u^3 : ℝ) : ℂ) := by simp [y,V,U]
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hDE : 0 < D+E := add_pos hD hE
  have hz : z = ((2*Real.pi/3 : ℝ) : ℂ)*Complex.I := by
    dsimp [z]
    push_cast
    ring
  have hzconj : conj z = -z := by
    rw [hz, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hw3 : w^3 = 1 := by
    change (Complex.exp z)^3 = 1
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 1
    congr 1
    dsimp [z]
    push_cast
    ring
  have hwim : 0 < w.im := by
    change 0 < (Complex.exp z).im
    rw [hz, Complex.exp_im]
    have hs : 0 < Real.sin (2*Real.pi/3) :=
      Real.sin_pos_of_pos_of_lt_pi
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    simpa [Complex.mul_im, Complex.mul_re] using hs
  have hwSum : w^2+w+1 = 0 := by
    have hf : (w-1)*(w^2+w+1) = 0 := by linear_combination hw3
    have hn : w-1 ≠ 0 := by
      intro h
      have hh := congrArg Complex.im (sub_eq_zero.mp h)
      simp at hh
      linarith
    exact (mul_eq_zero.mp hf).resolve_left hn
  have hwconj : w^2 = conj w := by
    have hm : w * conj w = 1 := by
      change Complex.exp z * conj (Complex.exp z) = 1
      rw [← Complex.exp_conj, ← Complex.exp_add, hzconj, add_neg_cancel,
        Complex.exp_zero]
    have hn : w ≠ 0 := Complex.exp_ne_zero z
    apply mul_left_cancel₀ hn
    calc
      w*w^2 = w^3 := by ring
      _ = 1 := hw3
      _ = w*conj w := hm.symm
  have hBim : 0 < B.im := by
    rw [hB,hd,he]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, zero_add, add_zero]
    exact mul_pos hE hwim
  have hBC : C = conj B := by
    rw [hC,hB,hd,he,hwconj]
    simp
  have hBarg : B.arg ≠ Real.pi := by
    intro hp
    exact (ne_of_gt hBim) (Complex.arg_eq_pi_iff.mp hp).2
  have ha : a = (alpha : ℂ) := by
    change ch1SquareRoot A = (Real.sqrt (D+E) : ℂ)
    have hs : (Real.sqrt (D+E) : ℂ)^2 = ((D+E : ℝ) : ℂ) := by
      exact_mod_cast (Real.sq_sqrt hDE.le)
    rw [hA,hd,he,← Complex.ofReal_add,← hs]
    unfold ch1SquareRoot
    rw [one_div]
    exact Complex.sq_cpow_two_inv (by
      simpa only [Complex.ofReal_re] using (Real.sqrt_pos.2 hDE))
  have hc : c = conj b := by
    change ch1SquareRoot C = conj (ch1SquareRoot B)
    rw [hBC]
    unfold ch1SquareRoot
    have hcast : ((1/2 : ℝ) : ℂ) = (1/2 : ℂ) := by norm_num
    have hhalf : conj (1/2 : ℂ) = (1/2 : ℂ) := by
      rw [← hcast, Complex.conj_ofReal]
    rw [Complex.conj_cpow _ _ hBarg, hhalf]
  have ha2 : a^2 = d+e := (ferrari_sq A).trans hA
  have hb2 : b^2 = d+e*w := (ferrari_sq B).trans hB
  have hc2 : c^2 = d+e*w^2 := (ferrari_sq C).trans hC
  have hb0 : 0 ≤ b.re := by
    change 0 ≤ (B ^ (1 / 2 : ℂ)).re
    rw [one_div, Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have hbim : b.im ≠ 0 := by
    intro h
    have hbB : b^2 = B := ferrari_sq B
    have hh := congrArg Complex.im hbB
    rw [pow_two, Complex.mul_im, h] at hh
    simp at hh
    linarith
  have ha0 : 0 ≤ alpha := Real.sqrt_nonneg _
  have hasq : alpha^2 = D+E := Real.sq_sqrt hDE.le
  have halarge : u^3 < alpha := by
    by_contra! hn
    have hh := mul_nonneg (sub_nonneg.mpr hn)
      (add_nonneg (pow_nonneg hu.le 3) ha0)
    dsimp [D,E] at hasq
    nlinarith only [hasq, hh, hu, mul_pos hu hr]
  have hkpos : 0 < k := by
    let s : ℝ := u^5
    have hs : 0 ≤ s := pow_nonneg hu.le 5
    have hse : s*(r^3+s+11)=1 := hEta
    have h11 : 11*s ≤ 1 := by
      nlinarith only [hse, sq_nonneg s, mul_nonneg hs (pow_nonneg hr.le 3)]
    have hs1 : s ≤ 1 := by linarith
    have hss : s^2 ≤ s := by
      nlinarith only [mul_nonneg hs (sub_nonneg.mpr hs1)]
    have hk : k = 8-12*s-s^2 := by dsimp [k,s]; ring
    rw [hk]
    linarith
  have hEtaC : U^5*(P^3+U^5+11) = 1 := by
    dsimp [U,P]
    exact_mod_cast hEta
  have hDegC : (V-U^3)*(1+U*V^3) = 3*U^2*V^2 := by
    dsimp [U,V]
    exact_mod_cast hDeg
  have hSum : a^2+b^2+c^2 = 3*d := by
    rw [ha2,hb2,hc2]
    linear_combination e*hwSum
  have hPairs : a^2*b^2+a^2*c^2+b^2*c^2 = 3*d^2 := by
    rw [ha2,hb2,hc2]
    linear_combination (2*d*e+e^2)*hwSum + e^2*hw3
  have hABC : a^2*b^2*c^2 = d^3+e^3 := by
    rw [ha2,hb2,hc2]
    linear_combination (d^2*e+d*e^2)*hwSum + (d*e^2+e^3)*hw3
  have hProdSq : (U*a*b*c)^2 = K^2 := by
    calc
      (U*a*b*c)^2 = U^2*(a^2*b^2*c^2) := by ring
      _ = K^2 := by
        rw [hABC]
        dsimp [d,e,K]
        linear_combination 64*hEtaC
  have hProdCast : U*a*b*c = ((u*alpha*Complex.normSq b : ℝ) : ℂ) := by
    calc
      U*a*b*c = U*a*(b*conj b) := by rw [hc]; ring
      _ = _ := by rw [ha, Complex.mul_conj]; simp [U]
  have hProdSqR : (u*alpha*Complex.normSq b)^2 = k^2 := by
    rw [hProdCast,hK] at hProdSq
    exact_mod_cast hProdSq
  have hProdR : u*alpha*Complex.normSq b = k := by
    have hp : 0 ≤ u*alpha*Complex.normSq b :=
      mul_nonneg (mul_nonneg hu.le ha0) (Complex.normSq_nonneg _)
    apply (mul_self_inj_of_nonneg hp hkpos.le).mp
    simpa only [pow_two] using hProdSqR
  have hProd : U*a*b*c = K := by rw [hProdCast,hK,hProdR]
  have hPoly :
      (y+a-b-c)*(y+a+b+c)*(y-a+b-c)*(y-a-b+c) =
        y^4-2*(a^2+b^2+c^2)*y^2+8*a*b*c*y+
        ((a^2+b^2+c^2)^2-4*(a^2*b^2+a^2*c^2+b^2*c^2)) := by ring
  have hFac :
      U*((y+a-b-c)*(y+a+b+c)*(y-a+b-c)*(y-a-b+c)) = 0 := by
    rw [hPoly,hSum,hPairs]
    calc
      _ = U*(y^4-6*d*y^2-3*d^2)+8*(U*a*b*c)*y := by ring
      _ = 256*((V-U^3)*(1+U*V^3)-3*U^2*V^2) := by
        rw [hProd]
        dsimp [y,d,K]
        ring
      _ = 0 := by linear_combination 256*hDegC
  have hFac0 := (mul_eq_zero.mp hFac).resolve_left hU
  have hCases : y+a-b-c=0 ∨ y+a+b+c=0 ∨
      y-a+b-c=0 ∨ y-a-b+c=0 := by
    simpa only [mul_eq_zero, or_assoc] using hFac0
  have hFirst : y+a-b-c=0 := by
    rcases hCases with h | h | h | h
    · exact h
    · exfalso
      rw [ha,hc,hy] at h
      have hh := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.conj_re,
        Complex.zero_re] at hh
      linarith
    · exfalso
      rw [ha,hc,hy] at h
      have hh := congrArg Complex.im h
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im,
        Complex.conj_im, Complex.zero_im] at hh
      apply hbim
      linarith
    · exfalso
      rw [ha,hc,hy] at h
      have hh := congrArg Complex.im h
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im,
        Complex.conj_im, Complex.zero_im] at hh
      apply hbim
      linarith
  have hResult : 4*V = U^3-a+b+c := by
    dsimp [y] at hFirst
    linear_combination hFirst
  exact hResult

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped ComplexConjugate
open RNotes.PartI.Chapter02
theorem solution (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (4 * (ch1R ((3 * (Real.log q : ℂ))))) = (((((ch1R ((Real.log q : ℂ))) ^ 3) - (ch1SquareRoot ((((ch1R ((Real.log q : ℂ))) ^ 6) + ((ch1R ((Real.log q : ℂ))) * (8 + (4 * (((eulerF ((q : ℂ))) ^ 2) / ((Complex.exp (((Real.log q : ℂ) / 3))) * ((eulerF (((q : ℂ) ^ 5))) ^ 2)))))))))) + (ch1SquareRoot ((((ch1R ((Real.log q : ℂ))) ^ 6) + ((ch1R ((Real.log q : ℂ))) * (8 + ((4 * (((eulerF ((q : ℂ))) ^ 2) / ((Complex.exp (((Real.log q : ℂ) / 3))) *
        ((eulerF (((q : ℂ) ^ 5))) ^ 2)))) * (Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3)))))))))) + (ch1SquareRoot ((((ch1R ((Real.log q : ℂ))) ^ 6) + ((ch1R ((Real.log q : ℂ))) * (8 + ((4 * (((eulerF ((q : ℂ))) ^ 2) / ((Complex.exp (((Real.log q : ℂ) / 3))) * ((eulerF (((q : ℂ) ^ 5))) ^ 2)))) * ((Complex.exp ((((2 * (Real.pi : ℂ)) * Complex.I) / 3))) ^ 2)))))))) := by
  let u : ℝ := R q
  let v : ℝ := R (q^3)
  let r : ℝ := T1RRAnalytic.E q ^ 2 /
    (Real.exp (Real.log q / 3) * T1RRAnalytic.E (q^5) ^ 2)
  have h30 : 0 < q^3 := pow_pos h0 3
  have h31 : q^3 < 1 := T1RRAnalytic.pow_lt q h0 h1 3 (by decide)
  have h50 : 0 < q^5 := pow_pos h0 5
  have h51 : q^5 < 1 := T1RRAnalytic.pow_lt q h0 h1 5 (by decide)
  have hu : 0 < u := T1RRAnalytic.R_pos q h0 h1
  have hv : 0 < v := T1RRAnalytic.R_pos (q^3) h30 h31
  have he1 := T1RRAnalytic.E_pos q h0 h1
  have he5 := T1RRAnalytic.E_pos (q^5) h50 h51
  have hr : 0 < r := by
    dsimp [r]
    exact div_pos (pow_pos he1 _) (mul_pos (Real.exp_pos _) (pow_pos he5 _))
  have hroot : (Real.exp (Real.log q / 3))^3 = q := by
    rw [← Real.exp_nat_mul]
    rw [show ((3 : ℕ) : ℝ) * (Real.log q / 3) = Real.log q by push_cast; ring]
    exact Real.exp_log h0
  have hr3 : r^3 = T1RRAnalytic.E q ^ 6 /
      (q * T1RRAnalytic.E (q^5) ^ 6) := by
    simp [r, div_pow, mul_pow, ← pow_mul, hroot]
  have heq : 1/u^5-u^5-11 = r^3 := by
    rw [hr3]
    exact T1RRAnalytic.rr_fifth_real q h0 h1
  have hEta : u^5*(r^3+u^5+11)=1 := by
    calc
      u^5*(r^3+u^5+11) = u^5*(1/u^5) := by rw [← heq]; ring
      _ = 1 := by field_simp [hu.ne']
  have hDeg : (v-u^3)*(1+u*v^3)=3*u^2*v^2 :=
    RNotes.PartI.Chapter03.Entry_3_2_11.entry_3_2_11 q h0 h1
  have huc : ch1R (Real.log q : ℂ) = (u : ℂ) := ferrari_R_cast q h0 h1
  have hvc : ch1R (3*(Real.log q : ℂ)) = (v : ℂ) := by
    have hlog : (Real.log (q^3) : ℂ) = 3*(Real.log q : ℂ) := by
      rw [Real.log_pow]
      push_cast
      norm_num
    rw [← hlog]
    exact ferrari_R_cast (q^3) h30 h31
  have hrc : (r : ℂ) = eulerF (q : ℂ)^2 /
      (Complex.exp ((Real.log q : ℂ)/3) * eulerF ((q : ℂ)^5)^2) := by
    dsimp [r]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_exp, Complex.ofReal_ofNat]
    rw [T1RRAnalytic.E_cast q h0 h1, T1RRAnalytic.E_cast (q^5) h50 h51]
    push_cast <;> rfl
  rw [huc,hvc,← hrc]
  exact ferrari_positive u v r hu hv hr hEta hDeg
