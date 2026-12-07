-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_6_2_d_complex
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:21:32.495065+00:00
-- url     : https://prove2.me/submissions/77789b5c-d268-4339-8a66-f73d2f245414

import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_48.hex_2b.Def_RNotes_PartI_Chapter02_Entry_2_6_2
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_6_2_d_complex`

Title: Complex polynomial for (1-k)/(1+k).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.2, p. 83, u polynomial following (2.6.26).
Follows from: no rnote theorem. Real analogue: substitute `u = (1 - k)/(1 + k)` into the relation of the private `t1_W_relation` in `RNotes.PartI.Chapter02.Entry_2_6_2` (derivation unchecked); statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: the node is a complex-variable identity (`z : ℂ`, `z.re < 0`, `q = Complex.exp z`, fifth root `Complex.exp (z / 5)`, R as `ch02R q r = r * rrH q / rrG q`); rnote Chapter 2 works only with real `0 < q < 1`. No rnote theorem states this complex identity, so the node does not follow from rnote as is.
Difference: the node includes `1 + k ≠ 0` and the cleared polynomial `4 t^6 u^2 - (1 - t^6) u (1 - u^2) + (1 - u^2)^2 = 0`; no rnote statement of this form.
Difference: extra conjuncts `rrG (exp z) ≠ 0`, `rrG (exp z ^ 2) ≠ 0`, `thetaChi (-exp (5z)) ≠ 0`.
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_6_2` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

open scoped Topology BigOperators

section
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.Entry_2_5_1
open RNotes.PartI.Chapter02.Entry_2_6_2 (k U_val V_val P_val Q_val)

/-- U_val satisfies the parameterization from part01. -/
private theorem p262dc_U_val_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    U_val q = R q ^ 5 := by
  obtain ⟨_, _, hU, _⟩ := T1RRAnalytic.k_parameterization q hq0 hq1
  exact hU.symm

/-- V_val satisfies the parameterization from part02. -/
private theorem p262dc_V_val_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    V_val q = R (q ^ 2) ^ 5 := by
  obtain ⟨_, _, _, hV⟩ := T1RRAnalytic.k_parameterization q hq0 hq1
  exact hV.symm

/-- P_val^6 = 1/U_val - U_val - 11. -/
private theorem p262dc_P_val_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    P_val q ^ 6 = 1 / U_val q - U_val q - 11 := by
  have hP : P_val q =
      E251 q / (q ^ ((1 : ℝ) / 6) * E251 (q^5)) := by
    simpa only [P_val, f, neg_neg, E251] using
      (Entry_2_5_1.part01 q hq0 hq1).symm
  have hr : (q ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  rw [hP, div_pow, mul_pow, hr, p262dc_U_val_eq q hq0 hq1]
  simpa only [E251, T1RRAnalytic.E] using
    (T1RRAnalytic.rr_fifth_real q hq0 hq1).symm

/-- Q_val^6 = 1/V_val - V_val - 11. -/
private theorem p262dc_Q_val_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Q_val q ^ 6 = 1 / V_val q - V_val q - 11 := by
  have hQ : Q_val q =
      E251 (q^2) / (q ^ ((1 : ℝ) / 3) * E251 (q^10)) := by
    simpa only [Q_val, f, neg_neg, E251] using
      (Entry_2_5_1.part02 q hq0 hq1).symm
  have hr : (q ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hr2 : (q ^ ((1 : ℝ) / 6)) ^ (2 : ℕ) =
      q ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hr6 : (q ^ ((1 : ℝ) / 3)) ^ (6 : ℕ) = q^2 := by
    rw [← hr2]
    calc
      ((q ^ ((1 : ℝ) / 6)) ^ (2 : ℕ)) ^ (6 : ℕ) =
          ((q ^ ((1 : ℝ) / 6)) ^ (6 : ℕ)) ^ (2 : ℕ) := by ring
      _ = q^2 := by rw [hr]
  have hq20 : 0 < q^2 := pow_pos hq0 2
  have hq21 : q^2 < 1 :=
    pow_lt_one₀ hq0.le hq1 (by decide)
  rw [hQ, div_pow, mul_pow, hr6, p262dc_V_val_eq q hq0 hq1]
  have hp : (q ^ 2) ^ 5 = q ^ 10 := by ring
  simpa only [E251, T1RRAnalytic.E, hp] using
    (T1RRAnalytic.rr_fifth_real (q^2) hq20 hq21).symm

/-- P_val is positive. -/
private theorem p262dc_P_val_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < P_val q := by
  unfold P_val
  exact div_pos (s1_pos251 q hq0 hq1) (t1_pos251 q hq0 hq1)

/-- Q_val is positive. -/
private theorem p262dc_Q_val_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < Q_val q := by
  unfold Q_val
  exact div_pos (s1_pos251 q hq0 hq1) (pow_pos (t1_pos251 q hq0 hq1) 2)

/-- The main connection theorem using reduced. -/
private theorem p262dc_t1_s1_k_connection (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let k := k q
    let t := t1 q
    let s := s1 q
    let U := U_val q
    let V := V_val q
    let P := P_val q
    let Q := Q_val q
    0 < T1RRAlgebra.W k ∧ T1RRAlgebra.W k < 1/4 ∧
      t ^ 6 = T1RRAlgebra.W k * (1 - 4 * T1RRAlgebra.W k) / (1 + T1RRAlgebra.W k) ∧
      s ^ 2 = 1 - 4 * T1RRAlgebra.W k := by
  dsimp only
  have hk0 : 0 < k q := T1RRAnalytic.k_pos q hq0 hq1
  have hk1 : k q < 1 := T1RRAnalytic.k_lt_one q hq0 hq1
  have ht0 : 0 < t1 q := t1_pos251 q hq0 hq1
  have hs0 : 0 < s1 q := s1_pos251 q hq0 hq1
  have hP0 : 0 < P_val q := p262dc_P_val_pos q hq0 hq1
  have hQ0 : 0 < Q_val q := p262dc_Q_val_pos q hq0 hq1
  have hU : U_val q = k q * ((1 - k q) / (1 + k q)) ^ 2 := by rfl
  have hV : V_val q = k q ^ 2 / ((1 - k q) / (1 + k q)) := by rfl
  have hP : P_val q ^ 6 = 1 / U_val q - U_val q - 11 := p262dc_P_val_eq q hq0 hq1
  have hQ : Q_val q ^ 6 = 1 / V_val q - V_val q - 11 := p262dc_Q_val_eq q hq0 hq1
  have hPt : P_val q = s1 q / t1 q := by rfl
  have hQt : Q_val q = s1 q / t1 q ^ 2 := by rfl
  exact T1RRAlgebra.reduced (k q) (t1 q) (s1 q) (U_val q) (V_val q) (P_val q) (Q_val q)
    hk0 hk1 ht0 hs0 hP0 hQ0 hU hV hP hQ hPt hQt

private theorem p262dc_clear (u T : ℝ) (hu0 : 0 < u) (hu1 : u < 1)
    (hT : T = T1RRAlgebra.W u * (1 - 4 * T1RRAlgebra.W u) /
      (1 + T1RRAlgebra.W u)) :
    T * (1 - u^2)^2 - (1 - T) * u * (1 - u^2) + 4 * u^2 = 0 := by
  let d : ℝ := 1 - u^2
  let w : ℝ := T1RRAlgebra.W u
  have hd : 0 < d := by
    dsimp [d]
    rw [show 1 - u^2 = (1-u)*(1+u) by ring]
    exact mul_pos (sub_pos.mpr hu1) (by linarith)
  have hw0 : 0 < w := div_pos hu0 hd
  have hw : w * d = u :=
    ((div_eq_iff hd.ne').mp (show u / d = w from rfl)).symm
  have hplus : 1 + w ≠ 0 := by
    have hpos : 0 < 1 + w := by linarith
    exact hpos.ne'
  have hh : w * (1 - 4*w) = T * (1+w) :=
    (div_eq_iff hplus).mp hT.symm
  change T*d^2 - (1-T)*u*d + 4*u^2 = 0
  calc
    _ = (T*(1+w) - w*(1-4*w))*d^2 := by
      rw [← hw] <;> ring
    _ = 0 := by rw [← hh, sub_self, zero_mul]

private theorem p262dc_real_poly (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (t1 q)^6 * (1 - (R q * R (q^2)^2)^2)^2 -
      (1 - (t1 q)^6) * (R q * R (q^2)^2) *
        (1 - (R q * R (q^2)^2)^2) + 4 * (R q * R (q^2)^2)^2 = 0 := by
  obtain ⟨_, _, ht, _⟩ := p262dc_t1_s1_k_connection q hq0 hq1
  have hk0 : 0 < k q := T1RRAnalytic.k_pos q hq0 hq1
  have hk1 : k q < 1 := T1RRAnalytic.k_lt_one q hq0 hq1
  simpa only [k] using p262dc_clear (k q) ((t1 q)^6) hk0 hk1 ht

end

open RNotes.PartI.Chapter02 (R qPochR chi_neg)
open RNotes.PartI.Chapter02.Entry_2_5_1 (t1)
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)

private theorem p262dc_poch (w : ℂ) (n : ℕ) :
    qPoch w w n = RNotes.Upstream.finiteQPochhammer w n := by
  induction n with
  | zero =>
      simp [qPoch, RNotes.Upstream.finiteQPochhammer,
        RNotesQseries.qPochhammer]
  | succ n ih =>
      change (∏ j ∈ Finset.range (n + 1), (1 - w * w ^ j)) =
        RNotes.Upstream.finiteQPochhammer w n * (1 - w ^ (n + 1))
      rw [Finset.prod_range_succ]
      change qPoch w w n * (1 - w * w ^ n) = _
      rw [ih, pow_succ, mul_comm (w ^ n) w]

private theorem p262dc_G (w : ℂ) : rrG w = RNotes.PartI.Chapter03.G w := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [p262dc_poch, pow_two]

private theorem p262dc_H (w : ℂ) : rrH w = RNotes.PartI.Chapter03.H w := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [p262dc_poch, show n ^ 2 + n = n * (n + 1) by ring]

/-- The product form at the nome r^5, with the fifth root r kept explicit. -/
private noncomputable def p262dcU (r : ℂ) : ℂ :=
  r * ((movingProduct 5 25 r * movingProduct 20 25 r) /
    (movingProduct 10 25 r * movingProduct 15 25 r))

private noncomputable def p262dcV (r : ℂ) : ℂ := p262dcU (r^2)

private noncomputable def p262dcK (r : ℂ) : ℂ :=
  p262dcU r * p262dcV r ^ 2

/-- Integer-power product expression for t1^6. -/
private noncomputable def p262dcT (r : ℂ) : ℂ :=
  r^5 * movingProduct 5 10 r ^ 6 / movingProduct 25 50 r ^ 6

private noncomputable def p262dcF (r : ℂ) : ℂ :=
  p262dcT r * (1 - p262dcK r ^ 2)^2 -
    (1 - p262dcT r) * p262dcK r * (1 - p262dcK r ^ 2) +
      4 * p262dcK r ^ 2

private theorem p262dc_chi_pow (r : ℂ) (a : ℕ) :
    thetaChi (-(r^a)) = movingProduct a (a*2) r := by
  unfold thetaChi movingProduct
  rw [neg_neg, neg_sq, pow_mul] <;> rfl

private theorem p262dc_U_eq (r : ℂ) :
    p262dcU r = r * RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC (r^5) := by
  unfold p262dcU RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC movingProduct
  simp only [← pow_mul]

private theorem p262dc_chR (r : ℂ) (hr : ‖r‖ < 1) :
    ch02R (r^5) r = p262dcU r := by
  have h5 : ‖r^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (by decide)
  rw [p262dc_U_eq, ch02R, p262dc_H, p262dc_G, mul_div_assoc,
    RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_eq_rrUnitC (r^5) h5]

private theorem p262dc_U_diff (r : ℂ) (hr : ‖r‖ < 1) :
    DifferentiableAt ℂ p262dcU r := by
  have hprod (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      DifferentiableAt ℂ (movingProduct a b) r :=
    differentiableAt_movingProduct a b ha hb hr
  have hn : DifferentiableAt ℂ
      (fun w => movingProduct 5 25 w * movingProduct 20 25 w) r :=
    (hprod 5 25 (by decide) (by decide)).mul
      (hprod 20 25 (by decide) (by decide))
  have hd : DifferentiableAt ℂ
      (fun w => movingProduct 10 25 w * movingProduct 15 25 w) r :=
    (hprod 10 25 (by decide) (by decide)).mul
      (hprod 15 25 (by decide) (by decide))
  have hd0 : movingProduct 10 25 r * movingProduct 15 25 r ≠ 0 :=
    mul_ne_zero (movingProduct_ne_zero 10 25 (by decide) (by decide) hr)
      (movingProduct_ne_zero 15 25 (by decide) (by decide) hr)
  unfold p262dcU
  exact differentiableAt_id.mul (hn.div hd hd0)

private theorem p262dc_T_diff (r : ℂ) (hr : ‖r‖ < 1) :
    DifferentiableAt ℂ p262dcT r := by
  have hid : DifferentiableAt ℂ (fun w : ℂ => w) r := differentiableAt_id
  have ha := differentiableAt_movingProduct 5 10 (by decide) (by decide) hr
  have hb := differentiableAt_movingProduct 25 50 (by decide) (by decide) hr
  have hb0 := movingProduct_ne_zero 25 50 (by decide) (by decide) hr
  unfold p262dcT
  exact ((hid.pow 5).mul (ha.pow 6)).div (hb.pow 6) (pow_ne_zero _ hb0)

private theorem p262dcF_analytic :
    AnalyticOnNhd ℂ p262dcF (Metric.ball (0 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro r hr
  have hn : ‖r‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hr
  have hn2 : ‖r^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hn (by decide)
  have hu := p262dc_U_diff r hn
  have hid : DifferentiableAt ℂ (fun w : ℂ => w) r := differentiableAt_id
  have hv : DifferentiableAt ℂ p262dcV r := by
    unfold p262dcV
    exact (p262dc_U_diff (r^2) hn2).comp r (hid.pow 2)
  have hk : DifferentiableAt ℂ p262dcK r := by
    unfold p262dcK
    exact hu.mul (hv.pow 2)
  have ht := p262dc_T_diff r hn
  have h1 : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) r :=
    differentiableAt_const (1 : ℂ)
  have h4 : DifferentiableAt ℂ (fun _ : ℂ => (4 : ℂ)) r :=
    differentiableAt_const (4 : ℂ)
  have hd : DifferentiableAt ℂ (fun w => 1 - p262dcK w ^ 2) r :=
    h1.sub (hk.pow 2)
  have hf : DifferentiableAt ℂ p262dcF r := by
    unfold p262dcF
    exact ((ht.mul (hd.pow 2)).sub (((h1.sub ht).mul hk).mul hd)).add
      (h4.mul (hk.pow 2))
  exact hf.differentiableWithinAt

private theorem p262dc_R_cast (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (R (x^5) : ℂ) = p262dcU (x : ℂ) := by
  have h50 : 0 < x^5 := pow_pos hx 5
  have h51 : x^5 < 1 := pow_lt_one₀ hx.le hx1 (by decide)
  have ha : |x^5| < 1 := by simpa only [abs_of_pos h50] using h51
  have hroot : (x^5)^((1:ℝ)/5) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  rw [p262dc_U_eq, RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit _ h50 h51,
    hroot, Complex.ofReal_mul,
    RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast _ ha, Complex.ofReal_pow]

private theorem p262dc_moving_cast (x : ℝ) (a b : ℕ)
    (hx : 0 < x) (hx1 : x < 1) (hb : b ≠ 0) :
    (qPochR (x^a) (x^b) : ℂ) = movingProduct a b (x : ℂ) := by
  have hab : |x^b| < 1 := by
    rw [abs_pow, abs_of_pos hx]
    exact pow_lt_one₀ hx.le hx1 hb
  simpa only [movingProduct, Complex.ofReal_pow] using
    RNotes.PartI.Chapter03.RRThetaBridge.qPochR_cast (x^a) (x^b) hab

private theorem p262dc_T_cast (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (t1 (x^5) : ℂ)^6 = p262dcT (x : ℂ) := by
  have hroot : ((x^5)^((1:ℝ)/6)) ^ (6 : ℕ) = x^5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (pow_nonneg hx.le 5)]
    norm_num
  have hT : (t1 (x^5))^6 =
      x^5 * qPochR (x^5) (x^10)^6 / qPochR (x^25) (x^50)^6 := by
    simp only [t1, chi_neg, div_pow, mul_pow, hroot, ← pow_mul]
  have hc := congrArg (fun y : ℝ => (y : ℂ)) hT
  push_cast at hc
  rw [p262dc_moving_cast x 5 10 hx hx1 (by decide),
    p262dc_moving_cast x 25 50 hx hx1 (by decide)] at hc
  exact hc

private theorem p262dcF_real (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    p262dcF (x : ℂ) = 0 := by
  have hx20 : 0 < x^2 := pow_pos hx 2
  have hx21 : x^2 < 1 := pow_lt_one₀ hx.le hx1 (by decide)
  have hx50 : 0 < x^5 := pow_pos hx 5
  have hx51 : x^5 < 1 := pow_lt_one₀ hx.le hx1 (by decide)
  have hp := p262dc_real_poly (x^5) hx50 hx51
  have hu := p262dc_R_cast x hx hx1
  have hv : (R ((x^5)^2) : ℂ) = p262dcV (x : ℂ) := by
    simpa only [p262dcV, Complex.ofReal_pow,
      show (x^2)^5 = (x^5)^2 by ring] using p262dc_R_cast (x^2) hx20 hx21
  have ht := p262dc_T_cast x hx hx1
  have hc := congrArg (fun y : ℝ => (y : ℂ)) hp
  push_cast at hc
  rw [ht, hu, hv] at hc
  unfold p262dcF p262dcK
  exact hc

private theorem p262dcF_zero (r : ℂ) (hr : ‖r‖ < 1) : p262dcF r = 0 := by
  have hcl : (0 : ℂ) ∈ closure
      ({w : ℂ | p262dcF w = (fun _ : ℂ => (0 : ℂ)) w} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x : ℝ := min (ε / 2) (1 / 2)
    have hx : 0 < x := lt_min (by linarith) (by norm_num)
    have hx1 : x < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hxε : x < ε := (min_le_left _ _).trans_lt (by linarith)
    have hxC0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    refine ⟨(x : ℂ), ⟨p262dcF_real x hx hx1, ?_⟩, ?_⟩
    · simpa only [Set.mem_singleton_iff] using hxC0
    · rw [dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
      exact hxε
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) (Metric.ball (0 : ℂ) 1) :=
    fun _ _ => analyticAt_const
  have he := p262dcF_analytic.eqOn_of_preconnected_of_mem_closure hzero
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self (by norm_num)) hcl
  exact he (by simpa only [Metric.mem_ball, dist_zero_right] using hr)

/-- The polynomial itself excludes k = -1, then the Mobius substitution is legal. -/
private theorem p262dc_transform (k T : ℂ)
    (hp : T * (1-k^2)^2 - (1-T)*k*(1-k^2) + 4*k^2 = 0) :
    let u := (1-k)/(1+k)
    1 + k ≠ 0 ∧
      4*T*u^2 - (1-T)*u*(1-u^2) + (1-u^2)^2 = 0 := by
  dsimp only
  have hplus : 1 + k ≠ 0 := by
    intro h
    have hk : k = -1 := by linear_combination h
    rw [hk] at hp
    norm_num at hp
  refine ⟨hplus, ?_⟩
  let u : ℂ := (1-k)/(1+k)
  change 4*T*u^2 - (1-T)*u*(1-u^2) + (1-u^2)^2 = 0
  have hm :
      (4*T*u^2 - (1-T)*u*(1-u^2) + (1-u^2)^2) * (1+k)^4 =
        4*(T*(1-k^2)^2 - (1-T)*k*(1-k^2) + 4*k^2) := by
    dsimp only [u]
    field_simp [hplus] <;> ring
  rw [hp, mul_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_right (pow_ne_zero _ hplus)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped Topology BigOperators
open RNotes.PartI.Chapter02 (R qPochR chi_neg)
open RNotes.PartI.Chapter02.Entry_2_5_1 (t1)
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
theorem solution (z : ℂ) (hz : z.re < 0) :
    rrG (Complex.exp z) ≠ 0 ∧
    rrG ((Complex.exp z) ^ 2) ≠ 0 ∧
    thetaChi (-Complex.exp (5 * z)) ≠ 0 ∧
    let q := Complex.exp z
    let r := Complex.exp (z / 5)
    let Rq := ch02R q r
    let Rq2 := ch02R (q ^ 2) (r ^ 2)
    let k := Rq * Rq2 ^ 2
    let t := ch02T1 z
    let u := (1 - k) / (1 + k)
    1 + k ≠ 0 ∧
      4 * t ^ 6 * u ^ 2 - (1 - t ^ 6) * u * (1 - u ^ 2) +
        (1 - u ^ 2) ^ 2 = 0 := by
  let r : ℂ := Complex.exp (z / 5)
  let q : ℂ := Complex.exp z
  have hr : ‖r‖ < 1 := by
    dsimp only [r]
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have he : (z / 5).re = z.re / 5 := by
      norm_num [Complex.div_re] <;> ring
    rw [he]
    linarith
  have hr2 : ‖r^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (by decide)
  have hq5 : r^5 = q := by
    dsimp only [r, q]
    rw [← Complex.exp_nat_mul]
    congr 1 <;> push_cast <;> ring
  have hq : ‖q‖ < 1 := by
    rw [← hq5, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (by decide)
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hG : rrG q ≠ 0 := by
    rw [p262dc_G]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk q hq
  have hG2 : rrG (q^2) ≠ 0 := by
    rw [p262dc_G]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk (q^2) hq2
  have hU : ch02R q r = p262dcU r := by
    rw [← hq5]
    exact p262dc_chR r hr
  have hV : ch02R (q^2) (r^2) = p262dcV r := by
    rw [← hq5, show (r^5)^2 = (r^2)^5 by ring]
    exact p262dc_chR (r^2) hr2
  have hq25 : r^25 = Complex.exp (5*z) := by
    dsimp only [r]
    rw [← Complex.exp_nat_mul]
    congr 1 <;> push_cast <;> ring
  have hchi : thetaChi (-q) = movingProduct 5 10 r := by
    rw [← hq5]
    exact p262dc_chi_pow r 5
  have hchi5 : thetaChi (-Complex.exp (5*z)) = movingProduct 25 50 r := by
    rw [← hq25]
    exact p262dc_chi_pow r 25
  have hchi0 : thetaChi (-Complex.exp (5*z)) ≠ 0 := by
    rw [hchi5]
    exact movingProduct_ne_zero 25 50 (by decide) (by decide) hr
  have hroot6 : Complex.exp (z/6)^6 = q := by
    dsimp only [q]
    rw [← Complex.exp_nat_mul]
    congr 1 <;> push_cast <;> ring
  have hT : ch02T1 z ^ 6 = p262dcT r := by
    unfold ch02T1 p262dcT
    change (Complex.exp (z/6) * thetaChi (-q) /
      thetaChi (-Complex.exp (5*z)))^6 = _
    rw [div_pow, mul_pow, hroot6, hchi, hchi5, hq5]
  let k : ℂ := ch02R q r * ch02R (q^2) (r^2)^2
  have hk : k = p262dcK r := by
    dsimp only [k, p262dcK]
    rw [hU, hV]
  refine ⟨hG, hG2, hchi0, ?_⟩
  change 1 + k ≠ 0 ∧
    4 * ch02T1 z ^ 6 * ((1-k)/(1+k))^2 -
      (1 - ch02T1 z ^ 6) * ((1-k)/(1+k)) * (1 - ((1-k)/(1+k))^2) +
      (1 - ((1-k)/(1+k))^2)^2 = 0
  rw [hk, hT]
  exact p262dc_transform (p262dcK r) (p262dcT r) (p262dcF_zero r hr)
