-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_6_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:17:46.981483+00:00
-- url     : https://prove2.me/submissions/0c5e42cb-78bc-4ffb-ac5d-f6e4d45bbbca

import Definitions.hex_a3.hex_33.Def_RamanujanLostNotebook_PartI_ch02_ch02Branch2
import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_33.hex_1a.Def_RamanujanLostNotebook_PartI_ch02_ch02RReal
import Definitions.hex_59.hex_91.Def_RamanujanLostNotebook_PartI_ch02_ch02T2
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_c2.hex_a5.Def_RNotes_PartI_Chapter02_Entry_2_6_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_6_1_b`

Title: Radical evaluation from t2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.1, p. 79.
Follows from: rnote theorem `RNotes.PartI.Chapter02.Entry_2_6_1.part02_of_le` (`R (q ^ 2) = rhs2 (t2 q)` for `0 < q ≤ exp(-π√2)`; via `RNotes.PartI.Chapter02.T2Analytic.both_of_le`); printed version refuted by `RNotes.PartI.Chapter02.Entry_2_6_1.not_literalStatement`; statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: domain/branch. The node covers all `0 < q < 1` using the sign `ch02Branch2 q` (`1` for `q ≤ exp(-π√2)`, `-1` beyond); rnote `Entry_2_6_1.part02_of_le` proves only `0 < q ≤ exp(-π√2)` (where the sign is `1`). For `exp(-π√2) < q < 1` rnote has no theorem (its `not_literalStatement` only refutes the `+` sign there), so that half of the node is NOT covered by rnote.
Difference: platform `ch02RReal q` is the real part of `q^(1/5) * rrH q / rrG q`; rnote `RNotes.PartI.Chapter02.R q` is the `limUnder` of the approximants `rrApprox q`. Link: `RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit` and `RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit`, plus agreement of `rrG`/`rrH` with rnote `G`/`H` (unchecked).
Difference: node `t = (ch02T2 (Real.log q)).re`, built from complex `thetaChi` and `Complex.exp (log q / 5)`; rnote `RNotes.PartI.Chapter02.Entry_2_6_1.t2 q = q^(1/5) * chi (-(q^(1/5))) / chi (-q ^ 5)` with real `chi x = qPochR (-x) (x ^ 2)`. Needs `Complex.exp (log q / 5) = q^(1/5)` and the real/complex product cast `RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast`.
Difference: rnote `rhs2 t = 1 / (4 * t ^ 2) * X * Y`; the node writes `X * Y / ((4 * t) * t)` with `4 * t * a`, `4 * t * b` for `2 * t * (√5 ± 1)`, and `ch02Branch2 q * A` in place of `A`.
Difference: the node uses `q * q` where rnote uses `q ^ 2` (in `ch02RReal (q * q)` and `rrG (q * q)`).
Difference: extra conjuncts `rrG (q * q) ≠ 0`, `thetaChi (-q ^ 5) ≠ 0`, `4 * t * t ≠ 0`, `0 ≤ 1 - t` and the radicands `≥ 0` (rnote `t2_pos` is private).
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_6_1` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T2Algebra
open RNotes.PartI.Chapter02.T2Analytic
open RNotes.PartI.Chapter02.T2Radicals (a b c j2 k2 X Y x y)
open scoped BigOperators

private theorem entry261b_poch_agree (q : ℂ) (n : ℕ) :
    qPoch q q n = RNotes.Upstream.finiteQPochhammer q n := by
  induction n with
  | zero =>
      simp [qPoch, RNotes.Upstream.finiteQPochhammer, RNotesQseries.qPochhammer]
  | succ n ih =>
      change (∏ k ∈ Finset.range (n + 1), (1 - q * q ^ k)) =
        RNotes.Upstream.finiteQPochhammer q n * (1 - q ^ (n + 1))
      rw [Finset.prod_range_succ]
      change qPoch q q n * (1 - q * q ^ n) = _
      rw [ih, pow_succ, mul_comm (q ^ n) q]

private theorem entry261b_G_agree (q : ℂ) :
    rrG q = RNotes.PartI.Chapter03.G q := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [entry261b_poch_agree, pow_two]

private theorem entry261b_H_agree (q : ℂ) :
    rrH q = RNotes.PartI.Chapter03.H q := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [entry261b_poch_agree, show n ^ 2 + n = n * (n + 1) by ring]

private theorem entry261b_R_agree (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    ch02RReal q = R q := by
  calc
    ch02RReal q = q ^ ((1 : ℝ) / 5) *
        (RNotes.PartI.Chapter03.H (q : ℂ) /
          RNotes.PartI.Chapter03.G (q : ℂ)).re := by
      unfold ch02RReal ch02R
      rw [entry261b_H_agree, entry261b_G_agree, mul_div_assoc]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Real.rpow_eq_pow]
    _ = R q :=
      (R_eq_of_tendsto
        (RNotes.PartI.Chapter03.RRConvergentBridge.rrApprox_tendsto_real_H_div_G
          q h0 h1)).symm

private theorem entry261b_chi_cast (r : ℝ) (hr : |r| < 1) :
    thetaChi (-(r : ℂ)) = (chi (-r) : ℂ) := by
  have hr2 : |r^2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg r) hr (by decide)
  unfold thetaChi
  rw [neg_neg, neg_sq, ← Complex.ofReal_pow, chi_neg]
  exact (RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast r (r^2) hr2).symm

private theorem entry261b_tCore_bridge (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    (ch02T2 ((Real.log q : ℝ) : ℂ)).re = tCore q ∧
      thetaChi (-Complex.exp (5 * ((Real.log q : ℝ) : ℂ))) ≠ 0 := by
  let r : ℝ := q^((1:ℝ)/5)
  have hr0 : 0 < r := Real.rpow_pos_of_pos h0 _
  have hr1 : r < 1 := Real.rpow_lt_one h0.le h1 (by norm_num)
  have hrabs : |r| < 1 := by simpa only [abs_of_pos hr0] using hr1
  have h5abs : |q^5| < 1 := abs_pow_lt q h0 h1 5 (by decide)
  have h5abs2 : |(q^5)^2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) h5abs (by decide)
  have hchi5 : 0 < chi (-(q^5)) := by
    rw [chi_neg]
    exact qPochR_pos _ _ h5abs h5abs2
  have hrreal : Real.exp (Real.log q / 5) = r := by
    dsimp only [r]
    rw [Real.rpow_def_of_pos h0]
    congr 1 <;> ring
  have h5real : Real.exp (5 * Real.log q) = q^5 := by
    calc
      _ = (Real.exp (Real.log q))^5 := by rw [← Real.exp_nat_mul]; norm_num
      _ = _ := by rw [Real.exp_log h0]
  have hrExp : Complex.exp (((Real.log q : ℝ) : ℂ) / 5) = (r : ℂ) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat] using
      congrArg (fun z : ℝ => (z : ℂ)) hrreal
  have h5Exp : Complex.exp (5 * ((Real.log q : ℝ) : ℂ)) = ((q^5 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      congrArg (fun z : ℝ => (z : ℂ)) h5real
  have ht : tCore q = r * chi (-r) / chi (-(q^5)) := tCore_eq q h0
  constructor
  · unfold ch02T2
    rw [hrExp, h5Exp, entry261b_chi_cast r hrabs,
      entry261b_chi_cast (q^5) h5abs, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, Complex.ofReal_re, ht]
  · rw [h5Exp, entry261b_chi_cast (q^5) h5abs]
    exact_mod_cast hchi5.ne'

/-- The quartic determines the signed square root on the whole real nome
interval, since the product of the two eta ratios is antitone. -/
private theorem entry261b_inverse (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    let t := tCore q
    0 < t ∧ t ≤ 1/3 ∧ 0 ≤ D t ∧
      1/R (q^2)-R (q^2) =
        (1-2*t+t^3+ch02Branch2 q*Real.sqrt (D t))/(2*t^2) := by
  let r := q^((1:ℝ)/5)
  have hr0 : 0 < r := Real.rpow_pos_of_pos h0 _
  have hr5 : r^5 = q := fifth_root q h0
  have hr1 : r < 1 := Real.rpow_lt_one h0.le h1 (by norm_num)
  let t := tCore q
  let p := P r
  let p2 := P (r^2)
  let s := p*t
  let u := R q
  let v := R (q^2)
  have ht : 0 < t := tR_pos r hr0 hr1
  have htb : t ≤ 1/3 := tR_le_third r hr0 hr1
  have hp : 0 < p := P_pos r hr0 hr1
  have hp2 : 0 < p2 := P_pos _ (pow_pos hr0 _) (pow_lt r hr0 hr1 2 (by decide))
  have hs : 0 < s := mul_pos hp ht
  have htPQ : t = p/p2 := tR_eq_PQ r hr0 hr1
  have htp : t*p2=p := (eq_div_iff hp2.ne').mp htPQ
  have hP : p=s/t := by
    dsimp only [s]
    field_simp [ht.ne']
  have hQ : p2=s/t^2 := by
    apply (eq_div_iff (pow_ne_zero _ ht.ne')).2
    dsimp only [s]
    linear_combination t*htp
  have hu : 0 < u := R_pos q h0 h1
  have hv : 0 < v := R_pos _ (pow_pos h0 _) (pow_lt q h0 h1 2 (by decide))
  have hPu := first_power r hr0 hr1
  rw [hr5] at hPu
  have hPv := first_power (r^2) (pow_pos hr0 _) (pow_lt r hr0 hr1 2 (by decide))
  rw [show (r^2)^5=q^2 by rw [← hr5]; ring] at hPv
  have hP' : p=1/u-1-u := hPu
  have hQ' : p2=1/v-1-v := hPv
  have hden : v+u^2 ≠ 0 := by positivity
  have hdeg : (v-u^2)/(v+u^2)=u*v^2 :=
    RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a q h0 h1
  have hcross := (div_eq_iff hden).mp hdeg
  have hc : cross u v=0 := by unfold cross; linear_combination hcross
  have hM := etaPoly_of_cross u v p p2 hu hv hP' hQ' hc
  have hquartic := quartic_of_eta t s p p2 ht hs hP hQ hM
  let w := 5*t^3/s
  have hw : 0 < w := by dsimp only [w]; positivity
  have hsw : s*w=5*t^3 := by
    dsimp only [w]
    field_simp [hs.ne'] <;> ring
  have hsw2 : s^2*w^2=25*t^6 := by
    calc
      _ = (s*w)^2 := by ring
      _ = _ := by rw [hsw]; ring
  have hh : s^2*(s^2+w^2-B t)=0 := by
    linear_combination hquartic+hsw2
  have hsum : s^2+w^2=B t :=
    sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hs.ne'))
  have hplus : (s+w)^2=A t^2 := by
    linear_combination hsum+2*hsw-A_square t
  have hminus : (s-w)^2=D t := by
    have hD : D t=B t-10*t^3 := by unfold D B; ring
    linear_combination hsum-2*hsw-hD
  have hd : 0 ≤ D t := hminus ▸ sq_nonneg (s-w)
  have hA : s+w=A t :=
    sq_unique (add_nonneg hs.le hw.le) (A_pos t ht htb).le hplus
  have hrel : (p*p2)*t^3=s^2 := by
    rw [hP,hQ]
    field_simp [ht.ne'] <;> ring
  have hsign : s-w=ch02Branch2 q*Real.sqrt (D t) := by
    by_cases hq : q ≤ Real.exp (-Real.pi*Real.sqrt 2)
    · have hrle : r ≤ r0 := by
        by_contra! hn
        have hpow : r0^5 < r^5 := by
          gcongr
          exact r0_pos.le
        rw [r0_pow, hr5] at hpow
        exact (not_lt_of_ge hq) hpow
      have hPQ : 5 ≤ p*p2 := PQ_ge_cutoff r hr0 hr1 hrle
      have hb : 5*t^3 ≤ s^2 := branch_from_PQ t s p p2 ht hP hQ hPQ
      have hwle : w ≤ s := by
        dsimp only [w]
        apply (div_le_iff₀ hs).2
        simpa only [pow_two] using hb
      rw [ch02Branch2, if_pos hq, one_mul]
      exact sq_unique (sub_nonneg.mpr hwle) (Real.sqrt_nonneg _)
        (hminus.trans (Real.sq_sqrt hd).symm)
    · have hrge : r0 ≤ r := by
        by_contra! hn
        have hpow := pow_le_pow_left₀ hr0.le hn.le 5
        rw [hr5, r0_pow] at hpow
        exact hq hpow
      have hPQ : p*p2 ≤ 5 := by
        rw [← PQ_at_cutoff]
        exact mul_le_mul
          (P_anti r0_pos r0_lt_one hr0 hr1 hrge)
          (P_anti (pow_pos r0_pos _) (pow_lt r0 r0_pos r0_lt_one 2 (by decide))
            (pow_pos hr0 _) (pow_lt r hr0 hr1 2 (by decide))
            (pow_le_pow_left₀ r0_pos.le hrge 2))
          hp2.le (P_pos r0 r0_pos r0_lt_one).le
      have hb : s^2 ≤ 5*t^3 := by
        rw [← hrel]
        exact mul_le_mul_of_nonneg_right hPQ (pow_nonneg ht.le 3)
      have hswle : s ≤ w := by
        dsimp only [w]
        apply (le_div_iff₀ hs).2
        simpa only [pow_two] using hb
      have hsq : (w-s)^2=(Real.sqrt (D t))^2 := by
        rw [show (w-s)^2=(s-w)^2 by ring, hminus, Real.sq_sqrt hd]
      have hh' := sq_unique (sub_nonneg.mpr hswle) (Real.sqrt_nonneg _) hsq
      rw [ch02Branch2, if_neg hq, neg_one_mul]
      linarith only [hh']
  have hroot : s=(A t+ch02Branch2 q*Real.sqrt (D t))/2 := by
    linarith only [hA,hsign]
  change 0 < t ∧ t ≤ 1/3 ∧ 0 ≤ D t ∧
    1/v-v=(1-2*t+t^3+ch02Branch2 q*Real.sqrt (D t))/(2*t^2)
  refine ⟨ht,htb,hd,?_⟩
  have hv' : 1/v-v=p2+1 := by linarith only [hQ']
  rw [hv',hQ,hroot]
  unfold A
  field_simp [ht.ne'] <;> ring

/-- Signed second radical pair on the whole nome interval. -/
private theorem entry261b_signed_radical (t e v : ℝ)
    (ht : 0 < t) (htb : t ≤ 1/3) (hv : 0 < v)
    (hd : 0 ≤ D t) (he : e=1 ∨ e= -1)
    (hinv : 1/v-v=(1-2*t+t^3+e*Real.sqrt (D t))/(2*t^2)) :
    0 ≤ X t ∧ 0 ≤ Y t ∧ v=(j2 t-e*x t)*(y t-k2 t)/(4*t^2) := by
  obtain ⟨ha1,ha2,hb0,_,hab,hm,_,_⟩ := T2Radicals.golden
  have ha0 : 0 < a := by linarith only [ha1]
  have ht1 : t < 1 := by linarith only [htb]
  have h1t : 0 ≤ 1-t := by linarith only [ht1]
  have hc : 0 < c t := Real.sqrt_pos.2 (by linarith only [ht1])
  have hc2 : (c t)^2=1-t := Real.sq_sqrt h1t
  have hat : a*t ≤ 2*(1/3:ℝ) :=
    mul_le_mul ha2.le htb ht.le (by norm_num)
  have hj : 0 < j2 t := mul_pos (by linarith only [hat]) hc
  have hk : 0 < k2 t := by
    unfold k2
    positivity
  have hj_sq : (j2 t)^2=(1-t)*(1-a*t)^2 := by
    unfold j2
    rw [mul_pow,hc2]
    ring
  have hk_sq : (k2 t)^2=(1-t)*(1+b*t)^2 := by
    unfold k2
    rw [mul_pow,hc2]
    ring
  have hYpos : 0 < Y t := by
    unfold Y
    exact add_pos_of_nonneg_of_pos (mul_nonneg h1t (sq_nonneg _)) (by positivity)
  have hXY := T2Radicals.disc_factor t
  have hX0 : 0 ≤ X t := by
    by_contra! hn
    have hneg := mul_neg_of_neg_of_pos hn hYpos
    linarith only [hneg,hXY,hd]
  have hx : 0 ≤ x t := Real.sqrt_nonneg _
  have hy : 0 ≤ y t := Real.sqrt_nonneg _
  have hx2 : (x t)^2=X t := Real.sq_sqrt hX0
  have hy2 : (y t)^2=Y t := Real.sq_sqrt hYpos.le
  have hxy : x t*y t=Real.sqrt (D t) := by
    apply sq_unique (mul_nonneg hx hy) (Real.sqrt_nonneg _)
    rw [mul_pow,hx2,hy2,hXY,Real.sq_sqrt hd]
  have he2 : e^2=1 := by
    rcases he with he | he <;> rw [he] <;> norm_num
  have h1 : (j2 t)^2-(e*x t)^2=4*a*t^2 := by
    rw [mul_pow,he2,one_mul,hj_sq,hx2]
    unfold X
    ring
  have h2 : (y t)^2-(k2 t)^2=4*b*t^2 := by
    rw [hy2,hk_sq]
    unfold Y
    ring
  have hpos1 : 0 < 4*a*t^2 := by positivity
  have hpos2 : 0 < 4*b*t^2 := by positivity
  have hJx : 0 < j2 t-e*x t := by
    by_contra! hn
    have hp := pow_le_pow_left₀ hj.le (sub_nonpos.mp hn) 2
    linarith only [hp,h1,hpos1]
  have hyK : 0 < y t-k2 t := by
    by_contra! hn
    have hp := pow_le_pow_left₀ hy (sub_nonpos.mp hn) 2
    linarith only [hp,h2,hpos2]
  let z := (j2 t-e*x t)*(y t-k2 t)/(4*t^2)
  let w := (j2 t+e*x t)*(y t+k2 t)/(4*t^2)
  have hz : 0 < z := by
    dsimp only [z]
    exact div_pos (mul_pos hJx hyK) (by positivity)
  have hzw : z*w=1 := by
    calc
      _ = (((j2 t)^2-(e*x t)^2)*((y t)^2-(k2 t)^2))/(16*t^4) := by
        dsimp only [z,w]
        field_simp [ht.ne'] <;> ring
      _ = (4*a*t^2)*(4*b*t^2)/(16*t^4) := by rw [h1,h2]
      _ = (a*b)*(16*t^4)/(16*t^4) := by ring
      _ = 1 := by rw [hm,one_mul]; exact div_self (by positivity)
  have hw : 1/z=w :=
    (div_eq_iff hz.ne').2 (by simpa only [mul_comm] using hzw.symm)
  have hJK : j2 t*k2 t=1-2*t+t^3 := by
    calc
      _ = (1-a*t)*(1+b*t)*(c t)^2 := by unfold j2 k2; ring
      _ = (1-(a-b)*t-(a*b)*t^2)*(1-t) := by rw [hc2]; ring
      _ = _ := by rw [hab,hm]; ring
  have hterm : e*x t*y t=e*Real.sqrt (D t) := by rw [mul_assoc,hxy]
  have hi : 1/z-z=(j2 t*k2 t+e*x t*y t)/(2*t^2) := by
    rw [hw]
    dsimp only [w,z]
    field_simp [ht.ne'] <;> ring
  rw [hJK,hterm] at hi
  exact ⟨hX0,hYpos.le,invsub_injective hv hz (hinv.trans hi.symm)⟩

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T2Algebra
open RNotes.PartI.Chapter02.T2Analytic
open RNotes.PartI.Chapter02.T2Radicals (a b c j2 k2 X Y x y)
open scoped BigOperators
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let t : ℝ := (ch02T2 (((Real.log q : ℝ) : ℂ))).re;
    let a : ℝ := ((Real.sqrt (5) + 1) / 2);
    let b : ℝ := ((Real.sqrt (5) - 1) / 2);
    let v : ℝ := Real.sqrt ((1 - t));
    let A : ℝ := Real.sqrt ((((1 - t) * ((1 + (t * a)) ^ 2)) - ((4 * t) * a)));
    let B : ℝ := Real.sqrt ((((1 - t) * ((1 - (t * b)) ^ 2)) + ((4 * t) * b)));
    (rrG (((q * q) : ℂ))) ≠ 0 ∧
    (thetaChi ((-Complex.exp ((5 * ((Real.log q : ℝ) : ℂ)))))) ≠ 0 ∧
    (((4 * t) * t)) ≠ 0 ∧
    0 ≤ ((1 - t)) ∧
    0 ≤ ((((1 - t) * ((1 + (t * a)) ^ 2)) - ((4 * t) * a))) ∧
    0 ≤ ((((1 - t) * ((1 - (t * b)) ^ 2)) + ((4 * t) * b))) ∧
    ch02RReal ((q * q)) =
      (((((1 - (t * a)) * v) - (ch02Branch2 (q) * A)) * (((-(1 + (t * b))) * v) + B)) / ((4 * t) * t)) := by
  dsimp only
  obtain ⟨hT,hden⟩ := entry261b_tCore_bridge q hq0 hq1
  rw [hT]
  let t := tCore q
  let e := ch02Branch2 q
  have hq20 : 0 < q^2 := pow_pos hq0 2
  have hq21 : q^2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  obtain ⟨ht,htb,hd,hinv⟩ := entry261b_inverse q hq0 hq1
  have ht' : 0 < t := ht
  have htb' : t ≤ 1/3 := htb
  have he : e=1 ∨ e= -1 := by
    dsimp only [e,ch02Branch2]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨hX,hY,hval⟩ := entry261b_signed_radical t e (R (q^2))
    ht' htb' (R_pos (q^2) hq20 hq21) hd he hinv
  have hG : rrG ((q^2 : ℝ) : ℂ) ≠ 0 := by
    rw [entry261b_G_agree]
    apply RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq20] using hq21
  have h4t : (4*t)*t ≠ 0 := ne_of_gt (by positivity)
  have ht1 : 0 ≤ 1-t := by linarith only [htb']
  have hXform : X t=(1-t)*(1+t*((Real.sqrt 5+1)/2))^2-
      (4*t)*((Real.sqrt 5+1)/2) := by
    unfold X a
    ring
  have hYform : Y t=(1-t)*(1-t*((Real.sqrt 5-1)/2))^2+
      (4*t)*((Real.sqrt 5-1)/2) := by
    unfold Y b
    ring
  refine ⟨?_,hden,h4t,ht1,?_,?_,?_⟩
  · first
    | simpa only [pow_two] using hG
    | simpa only [Complex.ofReal_pow, Complex.ofReal_mul, pow_two] using hG
  · simpa only [hXform] using hX
  · simpa only [hYform] using hY
  · rw [← pow_two q, entry261b_R_agree (q^2) hq20 hq21, hval]
    unfold j2 k2 c x y
    rw [hXform,hYform]
    unfold a b
    dsimp only [e,t]
    first
    | ring
    | field_simp [ht.ne'] <;> ring
