-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_3_13
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:01:38.014362+00:00
-- url     : https://prove2.me/submissions/ed4bec8b-567f-4289-b143-fe1f67caa3ca

import Definitions.hex_a2.hex_5e.Def_RamanujanLostNotebook_PartI_ch17_ch17Degree
import Definitions.hex_51.hex_21.Def_RamanujanLostNotebook_PartI_ch17_ch17K
import Definitions.hex_79.hex_f7.Def_RNotes_PartI_Chapter17_Entry_17_3_18
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_3_13`

Title: Corrected degree-31 elliptic modular identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.3.13, p. 387.
Follows from: only in part, from `RNotes.PartI.Chapter17.Entry_17_3_13.entry_17_3_13`. Statement def `RNotes.PartI.Chapter17.e17313` (Degree 31 a b, printed form of 17.3.13) exists, but entry_17_3_13 is `sorry` in Entry_17_3_13.lean (line 18), and the def is the printed form, which the node says is numerically false and corrects. Confidence high that this is the closest rnote declaration and that it is not a proof of the node. (That rnote theorem is not yet proved.)
Difference: rnote's e17313 is the printed formula: the four inner quantities under the outer square roots are fourth roots rp (...) (1/4) of products such as (1-sqrt a)*(1-sqrt b); the node replaces exactly these four by positive square roots Real.sqrt (...) (the node's own correction).
Difference: degree hypothesis: the node assumes ch17Degree n a b, i.e. n * ch17K (1 - a) / ch17K a = ch17K (1 - b) / ch17K b, with separate bounds 0 < a < 1, 0 < b < 1; rnote's hypothesis is Degree n a b = (0 < a < 1, 0 < b < 1, nome b = nome a ^ n) with nome a = exp (-pi * K (1 - a) / K a). ch17K and rnote's K are the same integral; the two conditions are equivalent by injectivity of Real.exp and exp x ^ n = exp (n * x) (unchecked in Lean).
Difference: rnote writes the second summand directly in terms of 1-a, 1-b (rp ((1-a)*(1-b)) (1/32) * (...)); the node writes it as omega31 (1-b) (1-a), the same expression with x = 1-b, y = 1-a (with the corrected square roots).
Difference: the rnote theorem is unproved (sorry), and since e17313 is the printed (false) form it could not be proved as stated.
-/
namespace RamanujanLostNotebook.PartI

namespace E17313
open RNotes RNotes.PartI.Chapter17
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.ClassInvariantBridge

set_option maxHeartbeats 4000000

private noncomputable def Z31 (q : ℝ) : ℝ :=
  thetaThree q * thetaThree (q ^ 31)

private noncomputable def X31 (q : ℝ) : ℝ :=
  thetaTwo q * thetaTwo (q ^ 31)

private noncomputable def Y31 (q : ℝ) : ℝ :=
  thetaFour q * thetaFour (q ^ 31)

private noncomputable def U31 (q : ℝ) : ℝ := Real.sqrt (Z31 q)
private noncomputable def V31 (q : ℝ) : ℝ := Real.sqrt (X31 q)
private noncomputable def W31 (q : ℝ) : ℝ := Real.sqrt (Y31 q)

private noncomputable def T31 (q : ℝ) : ℝ := Z31 (q ^ 2) + X31 (q ^ 2)
private noncomputable def M31 (q : ℝ) : ℝ :=
  Z31 q + X31 q + Y31 q -
    U31 q * V31 q - U31 q * W31 q - V31 q * W31 q

private lemma powlt31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1)
    (k : ℕ) (hk : 0 < k) : q ^ k < 1 :=
  pow_lt_one₀ h0.le h1 hk.ne'

private lemma pos31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < Z31 q ∧ 0 < X31 q ∧ 0 < Y31 q := by
  obtain ⟨ha, hb, hc⟩ := theta_constants_pos q h0 h1
  obtain ⟨ha', hb', hc'⟩ := theta_constants_pos (q ^ 31)
    (pow_pos h0 _) (powlt31 q h0 h1 31 (by norm_num))
  exact ⟨mul_pos hb hb', mul_pos ha ha', mul_pos hc hc'⟩

private lemma roots31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < U31 q ∧ 0 < V31 q ∧ 0 < W31 q := by
  obtain ⟨hz, hx, hy⟩ := pos31 q h0 h1
  exact ⟨Real.sqrt_pos.2 hz, Real.sqrt_pos.2 hx, Real.sqrt_pos.2 hy⟩

private lemma squares31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    U31 q ^ 2 = Z31 q ∧ V31 q ^ 2 = X31 q ∧ W31 q ^ 2 = Y31 q := by
  obtain ⟨hz, hx, hy⟩ := pos31 q h0 h1
  exact ⟨Real.sq_sqrt hz.le, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le⟩

private lemma positive_square_eq31 {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have hf : (a-b)*(a+b)=0 := by nlinarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (add_pos ha hb).ne')

private lemma theta34_product31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    thetaThree q * thetaFour q = thetaFour (q ^ 2) ^ 2 := by
  obtain ⟨h3, h4, _⟩ := theta_duplication q h0 h1
  have hp := theta_constants_pos q h0 h1
  have hp2 := theta_constants_pos (q ^ 2) (pow_pos h0 _)
    (powlt31 q h0 h1 2 (by norm_num))
  have hquart := theta_quartic (q ^ 2) (pow_pos h0 _)
    (powlt31 q h0 h1 2 (by norm_num))
  apply positive_square_eq31 (mul_pos hp.2.1 hp.2.2) (pow_pos hp2.2.2 _)
  rw [mul_pow, h3, h4]
  nlinarith only [hquart]

private lemma dup31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Z31 q ^ 2 + Y31 q ^ 2 =
      2 * (Z31 (q ^ 2) ^ 2 + X31 (q ^ 2) ^ 2) ∧
    X31 q ^ 2 = 4 * Z31 (q ^ 2) * X31 (q ^ 2) ∧
    Z31 q * Y31 q = Y31 (q ^ 2) ^ 2 ∧
    U31 q * W31 q = Y31 (q ^ 2) ∧
    X31 q = 2 * U31 (q ^ 2) * V31 (q ^ 2) := by
  have h70 : 0 < q ^ 31 := pow_pos h0 _
  have h71 : q ^ 31 < 1 := powlt31 q h0 h1 31 (by norm_num)
  have h20 : 0 < q ^ 2 := pow_pos h0 _
  have h21 : q ^ 2 < 1 := powlt31 q h0 h1 2 (by norm_num)
  obtain ⟨h3, h4, h2⟩ := theta_duplication q h0 h1
  obtain ⟨h331, h431, h231⟩ := theta_duplication (q ^ 31) h70 h71
  have hpow : (q ^ 31) ^ 2 = (q ^ 2) ^ 31 := by ring
  rw [hpow] at h331 h431 h231
  have hs : Z31 q ^ 2 + Y31 q ^ 2 =
      2 * (Z31 (q ^ 2) ^ 2 + X31 (q ^ 2) ^ 2) := by
    simp only [Z31, Y31, X31, mul_pow, h3, h4, h331, h431]
    ring
  have hx : X31 q ^ 2 = 4 * Z31 (q ^ 2) * X31 (q ^ 2) := by
    simp only [X31, Z31, mul_pow, h2, h231]
    ring
  have hzy : Z31 q * Y31 q = Y31 (q ^ 2) ^ 2 := by
    have ha := theta34_product31 q h0 h1
    have hb := theta34_product31 (q ^ 31) h70 h71
    rw [hpow] at hb
    unfold Z31 Y31
    calc
      _ = (thetaThree q * thetaFour q) *
          (thetaThree (q ^ 31) * thetaFour (q ^ 31)) := by ring
      _ = _ := by rw [ha, hb]; ring
  obtain ⟨hz, hx0, hy⟩ := pos31 q h0 h1
  obtain ⟨hz2, hx2, hy2⟩ := pos31 (q ^ 2) h20 h21
  obtain ⟨hu, hv, hw⟩ := roots31 q h0 h1
  obtain ⟨hu2, hv2, hw2⟩ := roots31 (q ^ 2) h20 h21
  obtain ⟨hus, hvs, hws⟩ := squares31 q h0 h1
  obtain ⟨hus2, hvs2, hws2⟩ := squares31 (q ^ 2) h20 h21
  refine ⟨hs, hx, hzy, ?_, ?_⟩
  · apply positive_square_eq31 (mul_pos hu hw) hy2
    rw [mul_pow, hus, hws, hzy]
  · apply positive_square_eq31 hx0 (mul_pos (mul_pos (by norm_num) hu2) hv2)
    rw [hx]
    simp only [mul_pow, hus2, hvs2]
    ring

private lemma T_pos31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    0 < T31 q := by
  obtain ⟨hz, hx, _⟩ := pos31 (q ^ 2) (pow_pos h0 _)
    (powlt31 q h0 h1 2 (by norm_num))
  exact add_pos hz hx

private lemma sum_sq31 (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    Z31 q ^ 2 + X31 q ^ 2 + Y31 q ^ 2 = 2 * T31 q ^ 2 := by
  obtain ⟨hs, hx, _, _, _⟩ := dup31 q h0 h1
  unfold T31
  linear_combination hs + hx

private lemma nome_sqrt31 (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    ellipticNome (Real.sqrt a) = nome a := by
  have hK (x : ℝ) (hx : 0 ≤ x) : completeEllipticK (Real.sqrt x) = K x := by
    unfold completeEllipticK K
    rw [Real.sq_sqrt hx]
  have hc : RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt a) =
      Real.sqrt (1 - a) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha.le]
  unfold ellipticNome ratioNome nome
  rw [hc, hK a ha.le, hK (1-a) (by linarith)]
  congr 1 <;> ring

private lemma uniform31 (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    0 < nome a ∧ nome a < 1 ∧
      a = thetaModulus (nome a) ^ 2 ∧
      1-a = thetaComplement (nome a) ^ 2 := by
  have hk0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hk1 : Real.sqrt a < 1 := by
    simpa using Real.sqrt_lt_sqrt ha.le ha1
  have hu := elliptic_nome_uniformization (Real.sqrt a) hk0 hk1
  dsimp only at hu
  rw [nome_sqrt31 a ha ha1] at hu
  obtain ⟨hq0, hq1, hk, hc, _⟩ := hu
  refine ⟨hq0, hq1, ?_, ?_⟩
  · rw [← hk, Real.sq_sqrt ha.le]
  · rw [← hc]
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt ha.le, Real.sq_sqrt (show 0 ≤ 1-a by linarith)]

private lemma eighth_fourth31 (t : ℝ) (ht : 0 < t) :
    ((t ^ (4 : ℕ)) ^ ((1 : ℝ) / 8)) ^ (2 : ℕ) = t := by
  rw [← Real.rpow_natCast_mul ht.le 4]
  rw [← Real.rpow_mul_natCast ht.le _ 2]
  rw [show ((4 : ℕ) : ℝ) * (1/8) * ((2 : ℕ) : ℝ) = 1 by norm_num,
    Real.rpow_one]

private lemma K_bridge (x : ℝ) (hx : 0 ≤ x) :
    K x = completeEllipticK (Real.sqrt x) := by
  unfold K completeEllipticK
  rw [Real.sq_sqrt hx]

private lemma nome_bridge (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ellipticNome (Real.sqrt x) = nome x := by
  unfold ellipticNome ratioNome nome
  rw [show RNotes.PartI.Chapter05.ClassInvariantDefs.compl (Real.sqrt x) = Real.sqrt (1-x) by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    rw [Real.sq_sqrt hx0.le],
    ← K_bridge (1-x) (by linarith), ← K_bridge x hx0.le]
  congr 1 <;> ring

private theorem parameter_data (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    let q := nome x
    0 < q ∧ q < 1 ∧
      Real.sqrt x = thetaTwo q^2/thetaThree q^2 ∧
      Real.sqrt (1-x) = thetaFour q^2/thetaThree q^2 ∧ 0 < K x := by
  have hk0 := Real.sqrt_pos.2 hx0
  have hk1 : Real.sqrt x < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hx0.le hx1
  have h := elliptic_nome_uniformization (Real.sqrt x) hk0 hk1
  dsimp only at h
  rw [nome_bridge x hx0 hx1] at h
  obtain ⟨hq0,hq1,hk,hc,hK⟩ := h
  unfold thetaModulus at hk
  unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl thetaComplement at hc
  rw [Real.sq_sqrt hx0.le] at hc
  refine ⟨hq0,hq1,hk,hc,?_⟩
  rw [K_bridge x hx0.le,hK]
  exact mul_pos (div_pos Real.pi_pos (by norm_num))
    (pow_pos (theta_constants_pos _ hq0 hq1).2.1 _)

private lemma fourth_inj (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y)
    (h : x^4=y^4) : x=y := by
  have hsum : 0 < x+y := by positivity
  have hsq : 0 < x^2+y^2 := by positivity
  have he : (x-y)*(x+y)*(x^2+y^2)=0 := by
    linear_combination h
  have hxy := (mul_eq_zero.mp he).resolve_right hsq.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_right hsum.ne')

private theorem reciprocal_degree (a b : ℝ) (h : Degree 31 a b) :
    Degree 31 (1-b) (1-a) := by
  rcases h with ⟨ha0,ha1,hb0,hb1,hn⟩
  have hac0 : 0 < 1-a := by linarith
  have hac1 : 1-a < 1 := by linarith
  have hbc0 : 0 < 1-b := by linarith
  have hbc1 : 1-b < 1 := by linarith
  have hKa := (parameter_data a ha0 ha1).2.2.2.2
  have hKb := (parameter_data b hb0 hb1).2.2.2.2
  have hKca := (parameter_data (1-a) hac0 hac1).2.2.2.2
  have hKcb := (parameter_data (1-b) hbc0 hbc1).2.2.2.2
  unfold nome at hn
  rw [← Real.exp_nat_mul] at hn
  have he := Real.exp_injective hn
  have hratio : K (1-b)/K b = 31*(K (1-a)/K a) := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero)
    calc
      (-Real.pi)*(K (1-b)/K b) =
          (31:ℝ)*((-Real.pi)*(K (1-a)/K a)) := by
        simpa only [Nat.cast_ofNat,mul_div_assoc] using he
      _ = _ := by ring
  have hprod : K (1-b)*K a = 31*K (1-a)*K b := by
    field_simp [hKa.ne',hKb.ne'] at hratio
    nlinarith only [hratio]
  have hc : K a / K (1-a) = 31*(K b/K (1-b)) := by
    field_simp [hKca.ne',hKcb.ne']
    nlinarith only [hprod]
  refine ⟨hbc0,hbc1,hac0,hac1,?_⟩
  unfold nome
  rw [show 1-(1-a)=a by ring,show 1-(1-b)=b by ring,← Real.exp_nat_mul]
  congr 1
  rw [mul_div_assoc,hc]
  ring

-- Recover the theta equation from the already proved Entry 17.3.18.
-- This is the forward part of that proof, with the public theorem used
-- to close the equation in the opposite direction.
private theorem M_at_nome (a b : ℝ) (hdeg : Degree 31 a b) :
    M31 (nome a) = T31 (nome a) := by
  have he : S a b = 1+rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4)-
      A a b-B a b-C a b :=
    RNotes.PartI.Chapter17.Entry_17_3_18.entry_17_3_18 a b hdeg
  rcases hdeg with ⟨ha, ha1, hb, hb1, hdeg⟩
  let q := nome a
  change nome b = q ^ 31 at hdeg
  obtain ⟨hq0, hq1, haM, haC⟩ := uniform31 a ha ha1
  obtain ⟨_, _, hbM, hbC⟩ := uniform31 b hb hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change a = thetaModulus q ^ 2 at haM
  change 1-a = thetaComplement q ^ 2 at haC
  rw [hdeg] at hbM hbC
  have hp := theta_constants_pos q hq0 hq1
  have hp31 := theta_constants_pos (q ^ 31) (pow_pos hq0 _)
    (powlt31 q hq0 hq1 31 (by norm_num))
  obtain ⟨hz, hx, hy⟩ := pos31 q hq0 hq1
  obtain ⟨hu, hv, hw⟩ := roots31 q hq0 hq1
  obtain ⟨hus, hvs, hws⟩ := squares31 q hq0 hq1
  have hab : a*b = (X31 q / Z31 q) ^ 4 := by
    rw [haM, hbM]
    unfold thetaModulus X31 Z31
    field_simp [hp.2.1.ne', hp31.2.1.ne'] <;> ring
  have hcomp : (1-a)*(1-b) = (Y31 q / Z31 q) ^ 4 := by
    rw [haC, hbC]
    unfold thetaComplement Y31 Z31
    field_simp [hp.2.1.ne', hp31.2.1.ne'] <;> ring
  have hA2 : A a b ^ 2 = X31 q / Z31 q := by
    unfold A
    rw [hab]
    exact eighth_fourth31 _ (div_pos hx hz)
  have hB2 : B a b ^ 2 = Y31 q / Z31 q := by
    unfold B
    rw [hcomp]
    exact eighth_fourth31 _ (div_pos hy hz)
  have hA0 : 0 < A a b := Real.rpow_pos_of_pos (mul_pos ha hb) _
  have hB0 : 0 < B a b :=
    Real.rpow_pos_of_pos (mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)) _
  have hC : C a b = A a b * B a b := by
    unfold C A B rp
    rw [show a*b*(1-a)*(1-b) = (a*b)*((1-a)*(1-b)) by ring]
    exact Real.mul_rpow (mul_nonneg ha.le hb.le)
      (mul_nonneg (sub_nonneg.mpr ha1.le) (sub_nonneg.mpr hb1.le))
  have hUA : U31 q * A a b = V31 q := by
    apply positive_square_eq31 (mul_pos hu hA0) hv
    rw [mul_pow, hus, hA2, hvs]
    field_simp [hz.ne'] <;> ring
  have hUB : U31 q * B a b = W31 q := by
    apply positive_square_eq31 (mul_pos hu hB0) hw
    rw [mul_pow, hus, hB2, hws]
    field_simp [hz.ne'] <;> ring
  have hqa : rp (a*b) (1/4) = X31 q / Z31 q := by
    rw [hab]
    change ((X31 q / Z31 q) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = X31 q / Z31 q
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 4) (div_pos hx hz).le (by decide))
  have hqb : rp ((1-a)*(1-b)) (1/4) = Y31 q / Z31 q := by
    rw [hcomp]
    change ((Y31 q / Z31 q) ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = Y31 q / Z31 q
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 4) (div_pos hy hz).le (by decide))
  have hZX : Z31 q * (X31 q / Z31 q) = X31 q := by
    field_simp [hz.ne'] <;> ring
  have hZY : Z31 q * (Y31 q / Z31 q) = Y31 q := by
    field_simp [hz.ne'] <;> ring
  have hM : Z31 q * (1+rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4)-
      A a b-B a b-C a b) = M31 q := by
    rw [hqa, hqb, hC]
    calc
      _ = Z31 q + Z31 q * (X31 q / Z31 q) + Z31 q * (Y31 q / Z31 q) -
          Z31 q * A a b - Z31 q * B a b - Z31 q * (A a b * B a b) := by ring
      _ = Z31 q + X31 q + Y31 q -
          U31 q * (U31 q * A a b) - U31 q * (U31 q * B a b) -
          (U31 q * A a b) * (U31 q * B a b) := by
        rw [hZX, hZY, ← hus]
        ring
      _ = _ := by rw [hUA, hUB]; unfold M31; ring
  have hsa : Real.sqrt (a*b) = (X31 q / Z31 q) ^ 2 := by
    rw [hab, show (X31 q / Z31 q)^4 = ((X31 q / Z31 q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hsb : Real.sqrt ((1-a)*(1-b)) = (Y31 q / Z31 q) ^ 2 := by
    rw [hcomp, show (Y31 q / Z31 q)^4 = ((Y31 q / Z31 q)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _)]
  have hrad : 0 < (1+Real.sqrt (a*b)+Real.sqrt ((1-a)*(1-b)))/2 := by positivity
  have hS0 : 0 < S a b := Real.sqrt_pos.2 hrad
  have hSsq : S a b ^ 2 = (1+(X31 q / Z31 q)^2+(Y31 q / Z31 q)^2)/2 := by
    unfold S
    rw [Real.sq_sqrt hrad.le, hsa, hsb]
  have hSrel : 2 * Z31 q ^ 2 * S a b ^ 2 =
      Z31 q ^ 2 + X31 q ^ 2 + Y31 q ^ 2 := by
    rw [hSsq]
    field_simp [hz.ne'] <;> ring
  have hST : Z31 q * S a b = T31 q := by
    apply positive_square_eq31 (mul_pos hz hS0) (T_pos31 q hq0 hq1)
    have hh := sum_sq31 q hq0 hq1
    rw [mul_pow]
    linear_combination (1/2 : ℝ) * hSrel + (1/2 : ℝ) * hh
  change M31 q = T31 q
  rw [← hM, ← hST, he]

-- The inverse nome statement for a modulus made from theta constants.
private lemma theta_nome (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    nome (thetaModulus q ^ 2) = q := by
  let r : ℝ := -Real.log q / Real.pi
  have hr : 0 < r :=
    div_pos (neg_pos.mpr (Real.log_neg h0 h1)) Real.pi_pos
  have hqr : ratioNome r = q := by
    unfold ratioNome
    rw [show -Real.pi * r = Real.log q by
      dsimp only [r]
      field_simp [Real.pi_ne_zero] <;> ring, Real.exp_log h0]
  have he := thetaModulus_period_ratio r hr
  rw [hqr] at he
  have hm := theta_modulus_properties q h0 h1
  have ha0 : 0 < thetaModulus q ^ 2 := pow_pos hm.1 _
  have ha1 : thetaModulus q ^ 2 < 1 :=
    pow_lt_one₀ hm.1.le hm.2.1 (by decide)
  rw [← nome_sqrt31 (thetaModulus q ^ 2) ha0 ha1, Real.sqrt_sq hm.1.le]
  unfold ellipticNome
  rw [he]
  exact hqr

private theorem M_eq (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    M31 q = T31 q := by
  let a := thetaModulus q ^ 2
  let b := thetaModulus (q ^ 31) ^ 2
  have hq31 : q ^ 31 < 1 := powlt31 q h0 h1 31 (by norm_num)
  have ha := theta_modulus_properties q h0 h1
  have hb := theta_modulus_properties (q ^ 31) (pow_pos h0 _) hq31
  have hna : nome a = q := theta_nome q h0 h1
  have hnb : nome b = q ^ 31 := theta_nome (q ^ 31) (pow_pos h0 _) hq31
  have hd : Degree 31 a b := ⟨pow_pos ha.1 _,
    pow_lt_one₀ ha.1.le ha.2.1 (by decide),
    pow_pos hb.1 _, pow_lt_one₀ hb.1.le hb.2.1 (by decide),
    by rw [hna, hnb]⟩
  have he := M_at_nome a b hd
  rw [hna] at he
  exact he

-- A purely algebraic consequence of the degree-31 equation at a half nome.
private theorem radical_core (u v w t : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (ht : 0 < t)
    (hM : t = u^2+v^2+w^2-u*v-u*w-v*w)
    (hsq : 2*t^2=u^4+v^4+w^4) :
    Real.sqrt (u*v*(t+w^2)) + Real.sqrt (v*w*(t+u^2)) = t-u*w := by
  let P := u^2+w^2
  let s := u+w
  let e := s*(P+v^2)-2*v*P
  let A := u*v*(t+w^2)
  let B := v*w*(t+u^2)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hs : 0 < s := add_pos hu hw
  have hD : 0 < t-u*w := by
    have heq : t^2-(u*w)^2=((u^2-w^2)^2+v^4)/2 := by
      linear_combination (1/2:ℝ)*hsq
    have hpos : 0 < t^2-(u*w)^2 := by rw [heq]; positivity
    by_contra! hn
    have hh := mul_nonpos_of_nonpos_of_nonneg hn (add_pos ht (mul_pos hu hw)).le
    nlinarith only [hh,hpos]
  have he : 0 < e := by
    have hse : s*e=(s*v-P)^2+2*u*w*P := by
      dsimp only [s,e,P]
      ring
    have hpos : 0 < s*e := by rw [hse]; dsimp only [P]; positivity
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hs.le hn)) hpos
  have hP : P^2-(t+u*w)^2=(t-u*w)^2-v^4 := by
    dsimp only [P]
    linear_combination -hsq
  have hC : P+v^2-(t+u*w)=v*s := by
    dsimp only [P,s]
    linear_combination -hM
  have hE : (t-u*w)^2-A-B=v*e := by
    dsimp only [A,B,e,s,P] at hP hC ⊢
    linear_combination -hP+(u^2+w^2+v^2+t+u*w)*hC
  have he2 : e^2=4*u*w*(t^2+t*P+(u*w)^2) := by
    dsimp only [e,s,P]
    rw [hM] at hsq ⊢
    linear_combination (u-w)^2*hsq
  have hAB : A*B=u*w*v^2*(t^2+t*P+(u*w)^2) := by
    dsimp only [A,B,P]
    ring
  have hAsq : (Real.sqrt A)^2=A := Real.sq_sqrt hA.le
  have hBsq : (Real.sqrt B)^2=B := Real.sq_sqrt hB.le
  have hcross : 2*Real.sqrt A*Real.sqrt B=v*e := by
    apply positive_square_eq31 (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hA))
      (Real.sqrt_pos.2 hB)) (mul_pos hv he)
    rw [mul_pow,mul_pow,hAsq,hBsq]
    linear_combination 4*hAB-v^2*he2
  change Real.sqrt A+Real.sqrt B=t-u*w
  apply positive_square_eq31 (add_pos (Real.sqrt_pos.2 hA) (Real.sqrt_pos.2 hB)) hD
  linear_combination hAsq+hBsq+hcross-hE

private lemma rpow_square (x c d : ℝ) (hx : 0 ≤ x) (hcd : c*2=d) :
    (Real.rpow x c)^2=Real.rpow x d := by
  have hh := (Real.rpow_mul_natCast hx c 2).symm
  rw [show c*((2:ℕ):ℝ)=d by simpa only [Nat.cast_ofNat] using hcd] at hh
  exact hh

private lemma rpow_fourth (x c d : ℝ) (hx : 0 ≤ x) (hcd : c*4=d) :
    (Real.rpow x c)^4=Real.rpow x d := by
  have hh := (Real.rpow_mul_natCast hx c 4).symm
  rw [show c*((4:ℕ):ℝ)=d by simpa only [Nat.cast_ofNat] using hcd] at hh
  exact hh

private noncomputable def scale31 : ℝ := Real.rpow 2 (1/4:ℝ)

private lemma scale31_pos : 0 < scale31 :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma scale31_fourth : scale31^4=2 := by
  unfold scale31
  rw [rpow_fourth 2 (1/4) 1 (by norm_num) (by norm_num)]
  exact Real.rpow_one (2:ℝ)

-- Raising to the fourth power avoids choosing a sign in any nested radical.
private lemma lane_value (x P L Z U V M : ℝ)
    (hx : 0 < x) (hp : 0 < P) (hl : 0 < L) (hz : 0 < Z)
    (hu : 0 < U) (hv : 0 < V) (hm : 0 < M)
    (hroot8 : V^2=2*Z*Real.rpow x (1/8:ℝ))
    (hpval : Real.sqrt P=U^2/Z)
    (hlval : L=M/Z) :
    scale31*Z*(Real.rpow x (1/32:ℝ)*Real.rpow P (1/8:ℝ)*Real.sqrt L) =
      Real.sqrt (U*V*M) := by
  have hxval : Real.rpow x (1/8:ℝ)=V^2/(2*Z) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ)≠0) hz.ne')).2
    linear_combination -hroot8
  have hx4 : (Real.rpow x (1/32:ℝ))^4=Real.rpow x (1/8:ℝ) :=
    rpow_fourth x (1/32) (1/8) hx.le (by norm_num)
  have hp4 : (Real.rpow P (1/8:ℝ))^4=Real.sqrt P := by
    rw [Real.sqrt_eq_rpow]
    exact rpow_fourth P (1/8) (1/2) hp.le (by norm_num)
  have hl4 : (Real.sqrt L)^4=L^2 := by
    rw [show (Real.sqrt L)^4=((Real.sqrt L)^2)^2 by ring,Real.sq_sqrt hl.le]
  have hr0 : 0 < U*V*M := by positivity
  have hr4 : (Real.sqrt (U*V*M))^4=(U*V*M)^2 := by
    rw [show (Real.sqrt (U*V*M))^4=((Real.sqrt (U*V*M))^2)^2 by ring,
      Real.sq_sqrt hr0.le]
  apply fourth_inj _ _
    (by
      exact mul_nonneg (mul_nonneg scale31_pos.le hz.le)
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hp.le _))
          (Real.sqrt_nonneg _)))
    (Real.sqrt_pos.2 hr0)
  calc
    _ = 2*Z^4*Real.rpow x (1/8:ℝ)*(U^2/Z)*(M/Z)^2 := by
      calc
        _ = 2*Z^4*Real.rpow x (1/8:ℝ)*Real.sqrt P*L^2 := by
          simp only [mul_pow,scale31_fourth,hx4,hp4,hl4] <;> ring
        _ = _ := by rw [hpval,hlval]
    _ = (U*V*M)^2 := by rw [hxval]; field_simp [hz.ne'] <;> ring
    _ = _ := hr4.symm

private noncomputable def omega31 (x y : ℝ) : ℝ :=
  Real.rpow (x * y) (1 / 32 : ℝ) *
    (Real.rpow ((1 + Real.sqrt x) * (1 + Real.sqrt y)) (1 / 8 : ℝ) *
        Real.sqrt
          (1 + Real.rpow (x * y) (1 / 4 : ℝ) +
            Real.sqrt ((1 - Real.sqrt x) * (1 - Real.sqrt y))) +
      Real.rpow ((1 - Real.sqrt x) * (1 - Real.sqrt y)) (1 / 8 : ℝ) *
        Real.sqrt
          (1 + Real.rpow (x * y) (1 / 4 : ℝ) +
            Real.sqrt ((1 + Real.sqrt x) * (1 + Real.sqrt y))))

private theorem one_side (a b : ℝ) (h : Degree 31 a b) :
    scale31*omega31 a b =
      1+Real.rpow (a*b) (1/4:ℝ)-Real.rpow ((1-a)*(1-b)) (1/4:ℝ) := by
  rcases h with ⟨ha0,ha1,hb0,hb1,hn⟩
  let q := nome a
  let r := nome b
  obtain ⟨hq0,hq1,ha,hac,_⟩ := parameter_data a ha0 ha1
  obtain ⟨hr0,hr1,hb,hbc,_⟩ := parameter_data b hb0 hb1
  change 0 < q at hq0
  change q < 1 at hq1
  change 0 < r at hr0
  change r < 1 at hr1
  change r=q^31 at hn
  change Real.sqrt a=thetaTwo q^2/thetaThree q^2 at ha
  change Real.sqrt (1-a)=thetaFour q^2/thetaThree q^2 at hac
  change Real.sqrt b=thetaTwo r^2/thetaThree r^2 at hb
  change Real.sqrt (1-b)=thetaFour r^2/thetaThree r^2 at hbc
  let p := Real.sqrt q
  have hp0 : 0 < p := Real.sqrt_pos.2 hq0
  have hp1 : p < 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hq0.le hq1
  have hpq : p^2=q := Real.sq_sqrt hq0.le
  have hpr : (p^31)^2=r := by
    calc
      _ = (p^2)^31 := by ring
      _ = r := by rw [hpq,hn]
  have hp31 : p^31<1 := powlt31 p hp0 hp1 31 (by norm_num)
  let Z := Z31 q
  let X := X31 q
  let Y := Y31 q
  let U := U31 p
  let V := V31 p
  let W := W31 p
  let T := T31 p
  obtain ⟨hZ,hX,hY⟩ := pos31 q hq0 hq1
  change 0 < Z at hZ
  change 0 < X at hX
  change 0 < Y at hY
  obtain ⟨hU,hV,hW⟩ := roots31 p hp0 hp1
  change 0 < U at hU
  change 0 < V at hV
  change 0 < W at hW
  obtain ⟨hU2,hV2,hW2⟩ := squares31 p hp0 hp1
  change U^2=Z31 p at hU2
  change V^2=X31 p at hV2
  change W^2=Y31 p at hW2
  have hT0 : 0 < T := T_pos31 p hp0 hp1
  have hT : T=Z+X := by
    change Z31 (p^2)+X31 (p^2)=Z+X
    rw [hpq]
  have hUW : U*W=Y := by
    have hh := (dup31 p hp0 hp1).2.2.2.1
    rw [hpq] at hh
    exact hh
  have hXsquare : (X31 p)^2=4*Z*X := by
    simpa only [hpq,Z,X] using (dup31 p hp0 hp1).2.1
  have hM : T=U^2+V^2+W^2-U*V-U*W-V*W := by
    have hh := M_eq p hp0 hp1
    change Z31 p+X31 p+Y31 p-U*V-U*W-V*W=T at hh
    rw [← hU2,← hV2,← hW2] at hh
    exact hh.symm
  have hsq : 2*T^2=U^4+V^4+W^4 := by
    have hh := sum_sq31 p hp0 hp1
    change (Z31 p)^2+(X31 p)^2+(Y31 p)^2=2*T^2 at hh
    rw [← hU2,← hV2,← hW2] at hh
    linear_combination -hh
  have hcore := radical_core U V W T hU hV hW hT0 hM hsq
  have hq3 := (theta_constants_pos q hq0 hq1).2.1
  have hr3 := (theta_constants_pos r hr0 hr1).2.1
  have hpPos := theta_constants_pos p hp0 hp1
  have hsPos := theta_constants_pos (p^31) (pow_pos hp0 _) hp31
  have hab : a*b=(X/Z)^4 := by
    change a*b=(thetaTwo q*thetaTwo (q^31)/
      (thetaThree q*thetaThree (q^31)))^4
    rw [← hn]
    calc
      _ = (Real.sqrt a)^2*(Real.sqrt b)^2 := by
        rw [Real.sq_sqrt ha0.le,Real.sq_sqrt hb0.le]
      _ = _ := by rw [ha,hb]; field_simp [hq3.ne',hr3.ne'] <;> ring
  have habc : (1-a)*(1-b)=(Y/Z)^4 := by
    change (1-a)*(1-b)=(thetaFour q*thetaFour (q^31)/
      (thetaThree q*thetaThree (q^31)))^4
    rw [← hn]
    calc
      _ = (Real.sqrt (1-a))^2*(Real.sqrt (1-b))^2 := by
        rw [Real.sq_sqrt (by linarith : 0≤1-a),Real.sq_sqrt (by linarith : 0≤1-b)]
      _ = _ := by rw [hac,hbc]; field_simp [hq3.ne',hr3.ne'] <;> ring
  have hroot : Real.rpow (a*b) (1/4:ℝ)=X/Z := by
    rw [hab]
    simpa only [Real.rpow_eq_pow,one_div,Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 4) (div_pos hX hZ).le (by decide))
  have hrootc : Real.rpow ((1-a)*(1-b)) (1/4:ℝ)=Y/Z := by
    rw [habc]
    simpa only [Real.rpow_eq_pow,one_div,Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n := 4) (div_pos hY hZ).le (by decide))
  have hab0 := mul_pos ha0 hb0
  have h8sq : (Real.rpow (a*b) (1/8:ℝ))^2=Real.rpow (a*b) (1/4:ℝ) :=
    rpow_square (a*b) (1/8) (1/4) hab0.le (by norm_num)
  have h8 : V^2=2*Z*Real.rpow (a*b) (1/8:ℝ) := by
    have hroot' : (a*b)^(1/4:ℝ)=X/Z := hroot
    simp only [Real.rpow_eq_pow] at h8sq
    apply positive_square_eq31 (pow_pos hV _)
      (mul_pos (mul_pos (by norm_num) hZ) (Real.rpow_pos_of_pos hab0 _))
    rw [hV2,hXsquare]
    simp only [Real.rpow_eq_pow,mul_pow,h8sq,hroot']
    field_simp [hZ.ne'] <;> ring
  let P := (1+Real.sqrt a)*(1+Real.sqrt b)
  let N := (1-Real.sqrt a)*(1-Real.sqrt b)
  have hP : 0 < P := by dsimp only [P]; positivity
  have hN : 0 < N := by
    have hsa : Real.sqrt a<1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt ha0.le ha1
    have hsb : Real.sqrt b<1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hb0.le hb1
    exact mul_pos (sub_pos.mpr hsa) (sub_pos.mpr hsb)
  obtain ⟨hp3,hp4,_⟩ := theta_duplication p hp0 hp1
  obtain ⟨hs3,hs4,_⟩ := theta_duplication (p^31) (pow_pos hp0 _) hp31
  rw [hpq] at hp3 hp4
  rw [hpr] at hs3 hs4
  have hPval : Real.sqrt P=U^2/Z := by
    rw [hU2]
    change Real.sqrt P=(thetaThree p*thetaThree (p^31))/
      (thetaThree q*thetaThree (q^31))
    rw [← hn]
    apply positive_square_eq31 (Real.sqrt_pos.2 hP)
      (div_pos (mul_pos hpPos.2.1 hsPos.2.1) (mul_pos hq3 hr3))
    rw [Real.sq_sqrt hP.le,div_pow,mul_pow,mul_pow,hp3,hs3]
    dsimp only [P]
    rw [ha,hb]
    field_simp [hq3.ne',hr3.ne'] <;> ring
  have hNval : Real.sqrt N=W^2/Z := by
    rw [hW2]
    change Real.sqrt N=(thetaFour p*thetaFour (p^31))/
      (thetaThree q*thetaThree (q^31))
    rw [← hn]
    apply positive_square_eq31 (Real.sqrt_pos.2 hN)
      (div_pos (mul_pos hpPos.2.2 hsPos.2.2) (mul_pos hq3 hr3))
    rw [Real.sq_sqrt hN.le,div_pow,mul_pow,mul_pow,hp4,hs4]
    dsimp only [N]
    rw [ha,hb]
    field_simp [hq3.ne',hr3.ne'] <;> ring
  let L := 1+Real.rpow (a*b) (1/4:ℝ)+Real.sqrt N
  let R := 1+Real.rpow (a*b) (1/4:ℝ)+Real.sqrt P
  have hL : L=(T+W^2)/Z := by
    dsimp only [L]
    rw [hroot,hNval,hT]
    field_simp [hZ.ne'] <;> ring
  have hR : R=(T+U^2)/Z := by
    dsimp only [R]
    rw [hroot,hPval,hT]
    field_simp [hZ.ne'] <;> ring
  have hTW : 0 < T+W^2 := by positivity
  have hTU : 0 < T+U^2 := by positivity
  have hl : 0 < L := by rw [hL]; exact div_pos hTW hZ
  have hr : 0 < R := by rw [hR]; exact div_pos hTU hZ
  have hplus := lane_value (a*b) P L Z U V (T+W^2)
    hab0 hP hl hZ hU hV hTW h8 hPval hL
  have hminus := lane_value (a*b) N R Z W V (T+U^2)
    hab0 hN hr hZ hW hV hTU h8 hNval hR
  have htot : scale31*Z*omega31 a b=T-U*W := by
    change scale31*Z*(Real.rpow (a*b) (1/32:ℝ)*
      (Real.rpow P (1/8:ℝ)*Real.sqrt L+Real.rpow N (1/8:ℝ)*Real.sqrt R))=_
    calc
      _ = scale31*Z*(Real.rpow (a*b) (1/32:ℝ)*Real.rpow P (1/8:ℝ)*Real.sqrt L)+
        scale31*Z*(Real.rpow (a*b) (1/32:ℝ)*Real.rpow N (1/8:ℝ)*Real.sqrt R) := by ring
      _ = _ := by rw [hplus,hminus]; simpa only [mul_comm W V] using hcore
  apply mul_left_cancel₀ hZ.ne'
  calc
    _ = scale31*Z*omega31 a b := by ring
    _ = T-U*W := htot
    _ = _ := by rw [hT,hUW,hroot,hrootc]; field_simp [hZ.ne'] <;> ring

theorem finish (a b : ℝ) (h : Degree 31 a b) :
    omega31 a b+omega31 (1-b) (1-a)=Real.rpow 2 (3/4:ℝ) := by
  have h1 := one_side a b h
  have h2 := one_side (1-b) (1-a) (reciprocal_degree a b h)
  have h2' : scale31*omega31 (1-b) (1-a)=
      1+Real.rpow ((1-a)*(1-b)) (1/4:ℝ)-Real.rpow (a*b) (1/4:ℝ) := by
    simpa only [show 1-(1-b)=b by ring,show 1-(1-a)=a by ring,mul_comm] using h2
  have hscale : scale31*Real.rpow 2 (3/4:ℝ)=2 := by
    unfold scale31
    change (2:ℝ)^(1/4:ℝ)*(2:ℝ)^(3/4:ℝ)=2
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2),
      show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one]
  apply mul_left_cancel₀ scale31_pos.ne'
  rw [hscale]
  linear_combination h1+h2'

end E17313

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1)
    (hdegree : ch17Degree 31 a b) :
    let omega31 : ℝ → ℝ → ℝ := fun x y =>
      Real.rpow (x * y) (1 / 32 : ℝ) *
        (Real.rpow ((1 + Real.sqrt x) * (1 + Real.sqrt y)) (1 / 8 : ℝ) *
            Real.sqrt
              (1 + Real.rpow (x * y) (1 / 4 : ℝ) +
                Real.sqrt ((1 - Real.sqrt x) * (1 - Real.sqrt y))) +
          Real.rpow ((1 - Real.sqrt x) * (1 - Real.sqrt y)) (1 / 8 : ℝ) *
            Real.sqrt
              (1 + Real.rpow (x * y) (1 / 4 : ℝ) +
                Real.sqrt ((1 + Real.sqrt x) * (1 + Real.sqrt y))))
    omega31 a b + omega31 (1 - b) (1 - a) =
      Real.rpow 2 (3 / 4 : ℝ) := by
  have hratio : (31 : ℝ) * (RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a) =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b := by
    change ((31 : ℕ) : ℝ) * RNotes.PartI.Chapter17.K (1 - a) /
      RNotes.PartI.Chapter17.K a =
      RNotes.PartI.Chapter17.K (1 - b) / RNotes.PartI.Chapter17.K b at hdegree
    simpa only [Nat.cast_ofNat, mul_div_assoc] using hdegree
  have hnome : RNotes.PartI.Chapter17.nome b =
      RNotes.PartI.Chapter17.nome a ^ (31 : ℕ) := by
    unfold RNotes.PartI.Chapter17.nome
    rw [← Real.exp_nat_mul]
    apply congrArg Real.exp
    simp only [Nat.cast_ofNat, mul_div_assoc]
    rw [← hratio]
    ring
  have hd : RNotes.PartI.Chapter17.Degree 31 a b :=
    ⟨ha0,ha1,hb0,hb1,hnome⟩
  exact E17313.finish a b hd