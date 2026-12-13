-- Prove2me | solution 1 for LongShortSI.proposition_1_i
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T21:26:02.775996+00:00
-- url     : https://prove2.me/submissions/4c8f8483-93b9-4128-af45-931c8e8ff860

import Mathlib
import Definitions.hex_26.hex_77.Def_LongShortSI_Model
import Definitions.hex_ec.hex_97.Def_LongShortSI_ClosedForms
import Theorems.hex_eb.hex_fe.Thm_LongShortSI_lemma_EC_1
import Theorems.hex_aa.hex_38.Thm_LongShortSI_lemma_EC_2
import Theorems.hex_c3.hex_e1.Thm_LongShortSI_ssi_threshold

open scoped NNReal
open LongShortSI

namespace LongShortSI.Prop1iAux

/-! ### 1. Basic algebraic positivity and closed-form bounds -/

def mb (d : ℝ) : ℝ := 30 - d * (9 + d * (3 - d))
def nb (d : ℝ) : ℝ := 30 - d * (9 + d)
def AY (d : ℝ) : ℝ :=
  1224 - d * (1224 - d * (162 + d * (246 - d * (78 + d * (12 - 5 * d)))))
def BY (d : ℝ) : ℝ :=
  306 - d * (459 - d * (54 + d * (93 - d * (18 + (5 - d) * d))))

lemma D_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < D d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : D d = 102 * (1 - d) ^ 4 + 327 * d * (1 - d) ^ 3 + 378 * d ^ 2 * (1 - d) ^ 2 +
      191 * d ^ 3 * (1 - d) + 36 * d ^ 4 := by unfold D; ring
  rw [hB]; positivity

lemma mb_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < mb d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : mb d = 30 * (1 - d) ^ 3 + 81 * d * (1 - d) ^ 2 + 69 * d ^ 2 * (1 - d) +
      19 * d ^ 3 := by unfold mb; ring
  rw [hB]; positivity

lemma nb_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < nb d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : nb d = 30 * (1 - d) ^ 2 + 51 * d * (1 - d) + 20 * d ^ 2 := by unfold nb; ring
  rw [hB]; positivity

lemma AY_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < AY d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : AY d = 1224 * (1 - d) ^ 6 + 6120 * d * (1 - d) ^ 5 + 12402 * d ^ 2 * (1 - d) ^ 4 +
      13134 * d ^ 3 * (1 - d) ^ 3 + 7752 * d ^ 4 * (1 - d) ^ 2 + 2442 * d ^ 5 * (1 - d) +
      323 * d ^ 6 := by unfold AY; ring
  rw [hB]; positivity

lemma hbarSS_pos {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < hbarSS a d := by
  have h1 : 0 < 1 - d := by linarith
  have h2 : 0 < 2 - d := by linarith
  have hnb := nb_pos hd0 hd1
  have hmb := mb_pos hd0 hd1
  unfold hbarSS
  rw [show (30 - d * (9 + d)) = nb d from rfl, show (30 - d * (9 + d * (3 - d))) = mb d from rfl]
  positivity

lemma w1SSI_at_zero (a d : ℝ) :
    w1SSI a d 0 = 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) / D d := by
  unfold w1SSI; ring

lemma w1SSI_at_hbarSS (a d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    w1SSI a d (hbarSS a d) = a * (1 - d) * (30 - 9 * d - 4 * d ^ 2 + d ^ 3) / ((2 - d) * mb d) := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have hmb : mb d ≠ 0 := (mb_pos hd0 hd1).ne'
  have h2m : 2 - d ≠ 0 := by linarith
  unfold w1SSI hbarSS
  rw [show (30 - d * (9 + d * (3 - d))) = mb d from rfl]
  field_simp; unfold D mb; ring

lemma linear_in_interval {f : ℝ → ℝ} {c0 c1 x0 x1 x : ℝ}
    (hf : ∀ t, f t = c0 + c1 * t) (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (h01 : x0 < x1) :
    min (f x0) (f x1) ≤ f x ∧ f x ≤ max (f x0) (f x1) := by
  set t := (x - x0) / (x1 - x0)
  have hgap : 0 < x1 - x0 := by linarith
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hgap.le
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := (div_le_one hgap).mpr (by linarith); linarith
  have hfx : f x = (1 - t) * f x0 + t * f x1 := by
    rw [hf x, hf x0, hf x1]; simp only [t]; field_simp [hgap.ne']; ring
  rw [hfx]
  exact ⟨by nlinarith [min_le_left (f x0) (f x1), min_le_right (f x0) (f x1)],
         by nlinarith [le_max_left (f x0) (f x1), le_max_right (f x0) (f x1)]⟩

lemma w1SSI_pos_and_lt {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh0 : 0 ≤ h) (hhb : h ≤ hbarSS a d) :
    0 < w1SSI a d h ∧ w1SSI a d h < a * (1 - d) := by
  have hD := D_pos hd0 hd1
  have hmb := mb_pos hd0 hd1
  have hhb_pos := hbarSS_pos ha hd0 hd1
  have h1m : 0 < 1 - d := by linarith
  have h2m : 0 < 2 - d := by linarith
  have h3m : 0 < 3 - d := by linarith
  have h3p : 0 < 3 + d := by linarith
  have hlin := linear_in_interval (f := w1SSI a d)
    (c0 := 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) / D d)
    (c1 := -(2 - d) * (6 - 9 * d + d ^ 3) / D d)
    (fun t => by unfold w1SSI; ring) hh0 hhb hhb_pos
  have hw0_pos : 0 < w1SSI a d 0 := by rw [w1SSI_at_zero]; positivity
  have hwhb_pos : 0 < w1SSI a d (hbarSS a d) := by
    rw [w1SSI_at_hbarSS a d hd0 hd1]
    have hq : 30 - 9 * d - 4 * d ^ 2 + d ^ 3 =
        30 * (1 - d) ^ 3 + 81 * d * (1 - d) ^ 2 + 68 * d ^ 2 * (1 - d) + 18 * d ^ 3 := by ring
    rw [hq]; positivity
  have hw0_lt : w1SSI a d 0 < a * (1 - d) := by
    rw [w1SSI_at_zero, div_lt_iff₀ hD]
    have hB : a * (1 - d) * D d - 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) =
        a * (1 - d) * (48 * (1 - d) ^ 4 + 129 * d * (1 - d) ^ 3 + 114 * d ^ 2 * (1 - d) ^ 2 +
          39 * d ^ 3 * (1 - d) + 4 * d ^ 4) := by unfold D; ring
    linarith [show 0 < a * (1 - d) * D d - 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) by rw [hB]; positivity]
  have hwhb_lt : w1SSI a d (hbarSS a d) < a * (1 - d) := by
    rw [w1SSI_at_hbarSS a d hd0 hd1, div_lt_iff₀ (by positivity)]
    have hB : a * (1 - d) * ((2 - d) * mb d) - a * (1 - d) * (30 - 9 * d - 4 * d ^ 2 + d ^ 3) =
        a * (1 - d) * (30 * (1 - d) ^ 4 + 81 * d * (1 - d) ^ 3 + 70 * d ^ 2 * (1 - d) ^ 2 +
          21 * d ^ 3 * (1 - d) + d ^ 4) := by unfold mb; ring
    linarith [show 0 < a * (1 - d) * ((2 - d) * mb d) - a * (1 - d) * (30 - 9 * d - 4 * d ^ 2 + d ^ 3) by
      rw [hB]; positivity]
  exact ⟨lt_of_lt_of_le (lt_min hw0_pos hwhb_pos) hlin.1,
    lt_of_le_of_lt hlin.2 (max_lt hw0_lt hwhb_lt)⟩

lemma w1SSI_add_h_gt_bound {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh0 : 0 ≤ h) (hhb : h ≤ hbarSS a d) :
    a * d * (1 - d) / (2 * (4 - d ^ 2)) < w1SSI a d h + h := by
  have hD := D_pos hd0 hd1
  have hmb := mb_pos hd0 hd1
  have hhb_pos := hbarSS_pos ha hd0 hd1
  have h1m : 0 < 1 - d := by linarith
  have h2m : 0 < 2 - d := by linarith
  have h4d : 0 < 4 - d ^ 2 := by nlinarith
  have hlin := linear_in_interval (f := fun t => w1SSI a d t + t)
    (c0 := 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) / D d)
    (c1 := 1 - (2 - d) * (6 - 9 * d + d ^ 3) / D d)
    (fun t => by unfold w1SSI; ring) hh0 hhb hhb_pos
  have h0 : a * d * (1 - d) / (2 * (4 - d ^ 2)) < w1SSI a d 0 + 0 := by
    rw [add_zero, w1SSI_at_zero, div_lt_div_iff₀ (by positivity) hD]
    have hB : 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) * (2 * (4 - d ^ 2)) - a * d * (1 - d) * D d =
        a * (1 - d) * (432 * (1 - d) ^ 5 + 1914 * d * (1 - d) ^ 4 + 3261 * d ^ 2 * (1 - d) ^ 3 +
          2662 * d ^ 3 * (1 - d) ^ 2 + 1041 * d ^ 4 * (1 - d) + 156 * d ^ 5) := by unfold D; ring
    linarith [show 0 < 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) * (2 * (4 - d ^ 2)) - a * d * (1 - d) * D d by
      rw [hB]; positivity]
  have hhb_ineq : a * d * (1 - d) / (2 * (4 - d ^ 2)) < w1SSI a d (hbarSS a d) + hbarSS a d := by
    have hval : w1SSI a d (hbarSS a d) + hbarSS a d =
        a * (1 - d) * ((2 - d) * (30 - 9 * d - 4 * d ^ 2 + d ^ 3) + nb d) / ((2 - d) ^ 2 * mb d) := by
      rw [w1SSI_at_hbarSS a d hd0 hd1]; unfold hbarSS
      rw [show (30 - d * (9 + d)) = nb d from rfl, show (30 - d * (9 + d * (3 - d))) = mb d from rfl]
      field_simp [h2m.ne', hmb.ne']
    rw [hval, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hB : a * (1 - d) * ((2 - d) * (30 - 9 * d - 4 * d ^ 2 + d ^ 3) + nb d) * (2 * (4 - d ^ 2)) -
        a * d * (1 - d) * ((2 - d) ^ 2 * mb d) =
        a * (1 - d) * (2 - d) * (360 * (1 - d) ^ 5 + 1692 * d * (1 - d) ^ 4 +
          3102 * d ^ 2 * (1 - d) ^ 3 + 2775 * d ^ 3 * (1 - d) ^ 2 + 1215 * d ^ 4 * (1 - d) +
          209 * d ^ 5) := by unfold nb mb; ring
    linarith [show 0 < a * (1 - d) * ((2 - d) * (30 - 9 * d - 4 * d ^ 2 + d ^ 3) + nb d) * (2 * (4 - d ^ 2)) -
        a * d * (1 - d) * ((2 - d) ^ 2 * mb d) by rw [hB]; positivity]
  exact lt_of_lt_of_le (lt_min h0 hhb_ineq) hlin.1

lemma PiSSI_gt_low_bound {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    7 * a ^ 2 * d * (1 - d) / (8 * (4 - d ^ 2)) < PiSSI a d h := by
  have hD := D_pos hd0 hd1
  have hAY := AY_pos hd0 hd1
  have h1m : 0 < 1 - d := by linarith
  have h1p : 0 < 1 + d := by linarith
  have h4d : 0 < 4 - d ^ 2 := by nlinarith
  have hcomp : PiSSI a d h =
      ((2 - d) * AY d * h - 2 * a * (1 - d) * BY d) ^ 2 / (2 * (1 - d) * (1 + d) * D d ^ 2 * AY d) +
      a ^ 2 * (1 - d) * (4 * (3 - d) ^ 3 * (3 + d) * (17 - d ^ 2) * AY d - 4 * BY d ^ 2) /
        (2 * (1 + d) * D d ^ 2 * AY d) := by
    unfold PiSSI Yc
    field_simp [hD.ne', hAY.ne', h1m.ne', h1p.ne']
    unfold AY BY; ring
  have hsq_nn : 0 ≤ ((2 - d) * AY d * h - 2 * a * (1 - d) * BY d) ^ 2 /
      (2 * (1 - d) * (1 + d) * D d ^ 2 * AY d) := by positivity
  suffices 7 * a ^ 2 * d * (1 - d) / (8 * (4 - d ^ 2)) <
      a ^ 2 * (1 - d) * (4 * (3 - d) ^ 3 * (3 + d) * (17 - d ^ 2) * AY d - 4 * BY d ^ 2) /
        (2 * (1 + d) * D d ^ 2 * AY d) by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hB : a ^ 2 * (1 - d) * (4 * (3 - d) ^ 3 * (3 + d) * (17 - d ^ 2) * AY d - 4 * BY d ^ 2) *
        (8 * (4 - d ^ 2)) -
      7 * a ^ 2 * d * (1 - d) * (2 * (1 + d) * D d ^ 2 * AY d) =
      2 * a ^ 2 * (1 - d) * D d ^ 2 *
        (9792 * (1 - d) ^ 8 + 69768 * d * (1 - d) ^ 7 + 210024 * d ^ 2 * (1 - d) ^ 6 +
          350802 * d ^ 3 * (1 - d) ^ 5 + 357730 * d ^ 4 * (1 - d) ^ 4 +
          228676 * d ^ 5 * (1 - d) ^ 3 + 88874 * d ^ 6 * (1 - d) ^ 2 +
          18783 * d ^ 7 * (1 - d) + 1574 * d ^ 8) := by
    unfold AY BY D; ring
  linarith [show 0 < a ^ 2 * (1 - d) * (4 * (3 - d) ^ 3 * (3 + d) * (17 - d ^ 2) * AY d - 4 * BY d ^ 2) *
      (8 * (4 - d ^ 2)) - 7 * a ^ 2 * d * (1 - d) * (2 * (1 + d) * D d ^ 2 * AY d) by rw [hB]; positivity]

/-! ### 2. Canonical period-2 continuation, region classification, and `R2Star ≤ R1Quad` -/

noncomputable def q2Star (a d : ℝ) (I : Product → ℝ) : Product → ℝ := q2EC2 a d I (wEC4 a d I)
noncomputable def R2Star (a d : ℝ) (I : Product → ℝ) : ℝ := resellerProfit2 a d I (wEC4 a d I) (q2Star a d I)
noncomputable def pi2Star (a d : ℝ) (I : Product → ℝ) (i : Product) : ℝ := wEC4 a d I i * q2Star a d I i
noncomputable def R4 (a d IA IB : ℝ) : ℝ := (a - IA - d * IB) * IA + (a - IB - d * IA) * IB
noncomputable def q1Lin (a d Ii Ij : ℝ) : ℝ := 2 * (Ibar a d Ij - Ii) / (4 - d ^ 2)
noncomputable def R1Quad (a d IA IB : ℝ) : ℝ :=
  R4 a d IA IB + q1Lin a d IA IB ^ 2 + q1Lin a d IB IA ^ 2 + 2 * d * q1Lin a d IA IB * q1Lin a d IB IA

lemma pair_wEC4 (a d : ℝ) (I : Product → ℝ) : pair (wEC4 a d I .A) (wEC4 a d I .B) = wEC4 a d I := by
  funext i; cases i <;> rfl

lemma stage2_resp2_eq {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ)} (h2b : Stage2bOptimal a d resp2)
    {I w2 : Product → ℝ} (hI : Nonneg I) (hw2 : Nonneg w2) :
    resp2 I w2 = q2EC2 a d I w2 := by
  have h1 := lemma_EC_1 a d ha hd0 hd1 I w2 hI hw2
  have hopt := h2b I hI w2 hw2
  exact h1.2.2 _ hopt.1 (le_antisymm (h1.2.1 _ hopt.1) (hopt.2 _ h1.1))

lemma stage2_outcome_eq {a d : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ)}
    {price2 : (Product → ℝ) → ℝ≥0 × ℝ≥0}
    (h2b : Stage2bOptimal a d resp2) (h2a : Stage2aNash resp2 price2)
    {I : Product → ℝ} (hI : Nonneg I) :
    resp2 I (price2Fun price2 I) = q2Star a d I ∧
    (∀ i, price2Fun price2 I i * resp2 I (price2Fun price2 I) i = pi2Star a d I i) ∧
    resellerProfit2 a d I (price2Fun price2 I) (resp2 I (price2Fun price2 I)) = R2Star a d I := by
  have h2 := lemma_EC_2 a d ha hd0 hd1 resp2 h2b
  by_cases hex : ∃ i, I i < a / (2 * (1 + d))
  · have hspec := h2.2.2 I hI hex
    have hwA : 0 ≤ wEC4 a d I .A := hspec.1
    have hwB : 0 ≤ wEC4 a d I .B := hspec.2.1
    have hneq := hspec.2.2.2 (price2 I).1 (price2 I).2 (h2a I hI)
    have hw_nn : Nonneg (wEC4 a d I) := fun i => by cases i <;> assumption
    have hq_eq : resp2 I (price2Fun price2 I) = q2Star a d I := by
      change resp2 I (pair ((price2 I).1 : ℝ) ((price2 I).2 : ℝ)) = q2EC2 a d I (wEC4 a d I)
      rw [hneq.1, pair_wEC4, stage2_resp2_eq ha hd0 hd1 h2b hI hw_nn]
    have hpay : ∀ i, price2Fun price2 I i * resp2 I (price2Fun price2 I) i = pi2Star a d I i := by
      intro i
      have hp := hneq.2 i
      unfold stage2Payoff at hp
      have hpair : pair (((wEC4 a d I .A).toNNReal : ℝ)) (((wEC4 a d I .B).toNNReal : ℝ)) = wEC4 a d I := by
        rw [Real.coe_toNNReal _ hwA, Real.coe_toNNReal _ hwB, pair_wEC4]
      rw [hpair, stage2_resp2_eq ha hd0 hd1 h2b hI hw_nn] at hp
      exact hp
    refine ⟨hq_eq, hpay, ?_⟩
    unfold R2Star resellerProfit2; rw [hpay .A, hpay .B, hq_eq]; rfl
  · push Not at hex
    have hzero := h2.2.1 I hI hex
    have hp_nn : Nonneg (price2Fun price2 I) := fun i => by cases i <;> exact NNReal.coe_nonneg _
    have hw_zero : ∀ i, wEC4 a d I i = 0 := by
      intro i
      have hIb : Ibar a d (I i.other) ≤ I i := by
        have h1 := h2.1.1; unfold Ibar at h1 ⊢
        have := hex i; have := hex i.other; nlinarith
      unfold wEC4
      rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1])]
    have hw_nn : Nonneg (wEC4 a d I) := fun i => by rw [hw_zero i]
    have hq1 : ∀ i, resp2 I (price2Fun price2 I) i = 0 := hzero _ hp_nn
    have hq2 : ∀ i, q2Star a d I i = 0 := fun i => by
      have := hzero (wEC4 a d I) hw_nn i
      rwa [stage2_resp2_eq ha hd0 hd1 h2b hI hw_nn] at this
    have hq_eq : resp2 I (price2Fun price2 I) = q2Star a d I := funext fun i => by rw [hq1 i, hq2 i]
    have hpay : ∀ i, price2Fun price2 I i * resp2 I (price2Fun price2 I) i = pi2Star a d I i := fun i => by
      unfold pi2Star; rw [hq1 i, hq2 i, mul_zero, mul_zero]
    refine ⟨hq_eq, hpay, ?_⟩
    unfold R2Star resellerProfit2; rw [hpay .A, hpay .B, hq_eq]; rfl

lemma Ibar_lt_half {a d x y : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hx : x < Ibar a d y) (hy : Ibar a d x ≤ y) :
    2 * (1 + d) * x < a := by
  have h1p : 0 < 1 + d := by linarith
  have h2p : 0 < 2 + d := by linarith
  unfold Ibar at hx hy
  have h4 : 4 * x + 2 * d * y < a * (2 + d) / (1 + d) := by linarith
  have h5 : a * (2 + d) / (1 + d) ≤ 4 * y + 2 * d * x := by linarith
  have hxy : x < y := by nlinarith
  have hcomb : (2 + d) * (2 * x) < (2 + d) * (a / (1 + d)) := by
    have h1 : (4 + 2 * d) * x < a * (2 + d) / (1 + d) := by nlinarith
    calc (2 + d) * (2 * x) = (4 + 2 * d) * x := by ring
      _ < a * (2 + d) / (1 + d) := h1
      _ = (2 + d) * (a / (1 + d)) := by ring
  have hxlt : 2 * x < a / (1 + d) := by nlinarith
  linarith [(lt_div_iff₀ h1p).mp hxlt]

lemma Ibar_le_Ihat_of_lt {a d x : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hx : 2 * (1 + d) * x < a) :
    Ibar a d x ≤ Ihat a d x ∧ (0 < d → Ibar a d x < Ihat a d x) := by
  have h1p : 0 < 1 + d := by linarith
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  have hdiff : Ihat a d x - Ibar a d x = d ^ 3 * (a - 2 * (1 + d) * x) / (4 * (1 + d) * (2 - d ^ 2)) := by
    unfold Ihat Ibar; field_simp [h1p.ne', h2d2.ne']; ring
  have hpos : 0 < a - 2 * (1 + d) * x := by linarith
  constructor
  · have : 0 ≤ d ^ 3 * (a - 2 * (1 + d) * x) / (4 * (1 + d) * (2 - d ^ 2)) := by positivity
    linarith
  · intro hdpos
    have : 0 < d ^ 3 * (a - 2 * (1 + d) * x) / (4 * (1 + d) * (2 - d ^ 2)) := by positivity
    linarith

lemma reg2_qA_pos {a d x y : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hx : x < Ibar a d y) (hbar : Ibar a d x ≤ y) (hhat : y < Ihat a d x) :
    0 < d ∧ 0 < a - 2 * d * x - 2 * y := by
  have hdpos : 0 < d := by
    rcases eq_or_lt_of_le hd0 with rfl | hp
    · unfold Ibar at hbar; unfold Ihat at hhat; linarith
    · exact hp
  have hxlt := Ibar_lt_half hd0 hd1 hx hbar
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  have hhat' : 2 * (2 - d ^ 2) * y < a * (2 - d) - 2 * d * x := by
    unfold Ihat at hhat; linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 - d ^ 2))).mp hhat]
  have hid : 2 * (2 - d ^ 2) * (a - 2 * d * x - 2 * y) =
      2 * (a * (2 - d) - 2 * d * x - 2 * (2 - d ^ 2) * y) + 2 * d * (1 - d) * (a - 2 * (1 + d) * x) := by ring
  have h1 : 0 < 2 * (a * (2 - d) - 2 * d * x - 2 * (2 - d ^ 2) * y) := by linarith
  have h1m : 0 < 1 - d := by linarith
  have hposa : 0 < a - 2 * (1 + d) * x := by linarith
  have h2 : 0 < 2 * d * (1 - d) * (a - 2 * (1 + d) * x) := by positivity
  exact ⟨hdpos, by nlinarith⟩

/-- Unified evaluation of `wEC4` and `q2Star` in each of the four branches for product `i`. -/
lemma eval_wEC4_q2Star (a : ℝ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (I : Product → ℝ) (i : Product) :
    (I i < Ibar a d (I i.other) ∧ I i.other < Ibar a d (I i) →
      wEC4 a d I i = 2 * (1 - d ^ 2) * q1Lin a d (I i) (I i.other) ∧
      q2Star a d I i = q1Lin a d (I i) (I i.other)) ∧
    (I i < Ibar a d (I i.other) ∧ Ibar a d (I i) ≤ I i.other ∧ I i.other < Ihat a d (I i) →
      0 < d ∧
      wEC4 a d I i = (1 - d) * (2 * (1 + d) * I i.other - a) / d ∧
      q2Star a d I i = (a - 2 * d * I i - 2 * I i.other) / (2 * d) ∧
      wEC4 a d I i.other = 0 ∧ q2Star a d I i.other = 0) ∧
    (I i < Ibar a d (I i.other) ∧ Ihat a d (I i) ≤ I i.other ∧ 2 * d * I i.other < a - 2 * I i →
      Ibar a d (I i) ≤ I i.other ∧
      wEC4 a d I i = (a - 2 * (I i + d * I i.other)) / 2 ∧
      q2Star a d I i = (a - 2 * (I i + d * I i.other)) / 4 ∧
      wEC4 a d I i.other = 0 ∧ q2Star a d I i.other = 0) ∧
    (Ibar a d (I i.other) ≤ I i ∧ Ibar a d (I i) ≤ I i.other →
      wEC4 a d I i = 0 ∧ q2Star a d I i = 0) ∧
    (I i < Ibar a d (I i.other) ∧ Ihat a d (I i) ≤ I i.other ∧ a - 2 * I i ≤ 2 * d * I i.other →
      wEC4 a d I i = 0 ∧ q2Star a d I i = 0 ∧ wEC4 a d I i.other = 0 ∧ q2Star a d I i.other = 0) := by
  have h1m : 0 < 1 - d := by linarith
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  have hoth : i.other.other = i := by cases i <;> rfl
  have hbar_le_hat : ∀ {x y}, x < Ibar a d y → Ihat a d x ≤ y → Ibar a d x ≤ y := fun {x y} h1 h2 => by
    by_contra hlt; push Not at hlt
    have hhat_lt : Ihat a d x < Ibar a d x := lt_of_le_of_lt h2 hlt
    have hdiff : Ihat a d x - Ibar a d x = d ^ 3 * (a - 2 * (1 + d) * x) / (4 * (1 + d) * (2 - d ^ 2)) := by
      unfold Ihat Ibar; field_simp [h1p.ne', h2d2.ne']; ring
    have hx_ge : a < 2 * (1 + d) * x := by
      by_contra hle; push Not at hle
      have hnn : 0 ≤ a - 2 * (1 + d) * x := by linarith
      have : 0 ≤ d ^ 3 * (a - 2 * (1 + d) * x) / (4 * (1 + d) * (2 - d ^ 2)) := by positivity
      linarith
    unfold Ibar at h1; unfold Ihat at h2
    have h4 : 4 * x + 2 * d * y < a * (2 + d) / (1 + d) := by linarith
    have hy' : a * (2 - d) - 2 * d * x ≤ 2 * (2 - d ^ 2) * y := by
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 - d ^ 2))).mp h2]
    have hcomb : (4 - 3 * d ^ 2) * (2 * (1 + d) * x - a) =
        (1 + d) * (2 - d ^ 2) * (4 * x + 2 * d * y - a * (2 + d) / (1 + d)) +
        d * (1 + d) * (a * (2 - d) - 2 * d * x - 2 * (2 - d ^ 2) * y) := by
      field_simp [h1p.ne']; ring
    have hterm1 : (1 + d) * (2 - d ^ 2) * (4 * x + 2 * d * y - a * (2 + d) / (1 + d)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have hterm2 : d * (1 + d) * (a * (2 - d) - 2 * d * x - 2 * (2 - d ^ 2) * y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have h43 : 0 < 4 - 3 * d ^ 2 := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have hwi : wEC4 a d I i = 2 * (1 - d ^ 2) * q1Lin a d (I i) (I i.other) := by
      unfold wEC4 q1Lin Ibar; rw [if_pos ⟨h1, h2⟩]; field_simp [h1p.ne', h4d2.ne']; ring
    have hwj : wEC4 a d I i.other = 2 * (1 - d ^ 2) * q1Lin a d (I i.other) (I i) := by
      unfold wEC4 q1Lin Ibar; rw [hoth, if_pos ⟨h2, h1⟩]; field_simp [h1p.ne', h4d2.ne']; ring
    have hwb1 : wEC4 a d I i ≤ wbar2 a d (I i) (wEC4 a d I i.other) := by
      rw [hwi, hwj]; unfold wbar2 q1Lin
      have hid : a * (1 - d) - 2 * (1 - d ^ 2) * I i + d * (2 * (1 - d ^ 2) * (2 * (Ibar a d (I i) - I i.other) / (4 - d ^ 2))) -
          2 * (1 - d ^ 2) * (2 * (Ibar a d (I i.other) - I i) / (4 - d ^ 2)) =
          4 * (1 - d ^ 2) * (Ibar a d (I i.other) - I i) / (4 - d ^ 2) := by
        unfold Ibar; field_simp [h1p.ne', h4d2.ne']; ring
      have : 0 < 4 * (1 - d ^ 2) * (Ibar a d (I i.other) - I i) / (4 - d ^ 2) := by
        have hgap : 0 < Ibar a d (I i.other) - I i := by linarith
        positivity
      linarith
    have hwb2 : wEC4 a d I i.other ≤ wbar2 a d (I i.other) (wEC4 a d I i) := by
      rw [hwi, hwj]; unfold wbar2 q1Lin
      have hid : a * (1 - d) - 2 * (1 - d ^ 2) * I i.other + d * (2 * (1 - d ^ 2) * (2 * (Ibar a d (I i.other) - I i) / (4 - d ^ 2))) -
          2 * (1 - d ^ 2) * (2 * (Ibar a d (I i) - I i.other) / (4 - d ^ 2)) =
          4 * (1 - d ^ 2) * (Ibar a d (I i) - I i.other) / (4 - d ^ 2) := by
        unfold Ibar; field_simp [h1p.ne', h4d2.ne']; ring
      have : 0 < 4 * (1 - d ^ 2) * (Ibar a d (I i) - I i.other) / (4 - d ^ 2) := by
        have hgap : 0 < Ibar a d (I i) - I i.other := by linarith
        positivity
      linarith
    refine ⟨hwi, ?_⟩
    unfold q2Star q2EC2; rw [if_pos ⟨hwb1, hwb2⟩, hwi, hwj]
    unfold q1Lin Ibar; field_simp [h1p.ne', h1d2.ne', h4d2.ne']; ring
  · rintro ⟨h1, h2, h3⟩
    rcases reg2_qA_pos hd0 hd1 h1 h2 h3 with ⟨hdpos, hqpos⟩
    have hwi : wEC4 a d I i = (1 - d) * (2 * (1 + d) * I i.other - a) / d := by
      unfold wEC4; rw [if_neg (fun h => by linarith [h.2]), if_pos ⟨h1, h2, h3⟩]
    have hwj : wEC4 a d I i.other = 0 := by
      unfold wEC4; rw [hoth]
      rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1])]
    have hwbj : wbar2 a d (I i.other) (wEC4 a d I i) = 0 := by
      rw [hwi]; unfold wbar2; field_simp [hdpos.ne']; ring
    have hwbi : wEC4 a d I i ≤ wbar2 a d (I i) (wEC4 a d I i.other) := by
      rw [hwi, hwj]; unfold wbar2
      have : a * (1 - d) - 2 * (1 - d ^ 2) * I i + d * 0 - (1 - d) * (2 * (1 + d) * I i.other - a) / d =
          (1 - d ^ 2) * (a - 2 * d * I i - 2 * I i.other) / d := by field_simp [hdpos.ne']; ring
      have : 0 < (1 - d ^ 2) * (a - 2 * d * I i - 2 * I i.other) / d := by positivity
      linarith
    refine ⟨hdpos, hwi, ?_, hwj, ?_⟩
    · unfold q2Star q2EC2; rw [if_pos ⟨hwbi, by rw [hwj, hwbj]⟩, hwi, hwj]
      field_simp [hdpos.ne', h1d2.ne']; ring
    · unfold q2Star q2EC2; rw [hoth, if_pos ⟨by rw [hwj, hwbj], hwbi⟩, hwi, hwj]
      field_simp [hdpos.ne', h1d2.ne']; ring
  · rintro ⟨h1, h2, h3⟩
    have hbar : Ibar a d (I i) ≤ I i.other := hbar_le_hat h1 h2
    have hwi : wEC4 a d I i = (a - 2 * (I i + d * I i.other)) / 2 := by
      unfold wEC4
      rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2.2]), if_pos ⟨h1, h2, h3⟩]
    have hwj : wEC4 a d I i.other = 0 := by
      unfold wEC4; rw [hoth]
      rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1])]
    have hhat' : a * (2 - d) - 2 * d * I i ≤ 2 * (2 - d ^ 2) * I i.other := by
      unfold Ihat at h2; linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 - d ^ 2))).mp h2]
    have hwbj_le : wbar2 a d (I i.other) (wEC4 a d I i) ≤ 0 := by
      rw [hwi]; unfold wbar2
      have : a * (1 - d) - 2 * (1 - d ^ 2) * I i.other + d * ((a - 2 * (I i + d * I i.other)) / 2) =
          (a * (2 - d) - 2 * d * I i - 2 * (2 - d ^ 2) * I i.other) / 2 := by ring
      linarith
    have hwbi : wEC4 a d I i ≤ wbar2 a d (I i) (wEC4 a d I i.other) := by
      rw [hwi, hwj]; unfold wbar2 at hwbj_le ⊢
      have hid : a * (1 - d) - 2 * (1 - d ^ 2) * I i + d * 0 - (a - 2 * (I i + d * I i.other)) / 2 =
          (1 - d ^ 2) * (a - 2 * (I i + d * I i.other)) / 2 -
          d * (a * (1 - d) - 2 * (1 - d ^ 2) * I i.other + d * ((a - 2 * (I i + d * I i.other)) / 2)) := by ring
      have hpos1 : 0 < (1 - d ^ 2) * (a - 2 * (I i + d * I i.other)) / 2 := by
        have hgap : 0 < a - 2 * (I i + d * I i.other) := by linarith
        positivity
      have hnp : d * (a * (1 - d) - 2 * (1 - d ^ 2) * I i.other + d * ((a - 2 * (I i + d * I i.other)) / 2)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hd0 (by rw [hwi] at hwbj_le; exact hwbj_le)
      linarith
    refine ⟨hbar, hwi, ?_, hwj, ?_⟩
    · unfold q2Star q2EC2
      by_cases hlt : wbar2 a d (I i.other) (wEC4 a d I i) < 0
      · rw [if_neg (fun h => by rw [hwj] at h; linarith [h.2]),
          if_pos ⟨by rw [hwi]; unfold what2; linarith, by rw [hwj]; exact hlt⟩, hwi]; ring
      · have hwbj0 : wbar2 a d (I i.other) (wEC4 a d I i) = 0 := le_antisymm hwbj_le (not_lt.mp hlt)
        rw [if_pos ⟨hwbi, by rw [hwj, hwbj0]⟩, hwi, hwj]
        rw [hwi] at hwbj0; unfold wbar2 at hwbj0
        have hmul : (a * (1 - d) - 2 * (1 - d ^ 2) * I i - (a - 2 * (I i + d * I i.other)) / 2 + d * 0) * 4 =
            (a - 2 * (I i + d * I i.other)) * (2 * (1 - d ^ 2)) := by
          linear_combination -4 * d * hwbj0
        field_simp [h1d2.ne']
        linarith
    · unfold q2Star q2EC2; rw [hoth]
      by_cases hlt : wbar2 a d (I i.other) (wEC4 a d I i) < 0
      · rw [if_neg (fun h => by rw [hwj] at h; linarith [h.1]), if_neg (fun h => by linarith [h.2])]
      · have hwbj0 : wbar2 a d (I i.other) (wEC4 a d I i) = 0 := le_antisymm hwbj_le (not_lt.mp hlt)
        rw [if_pos ⟨by rw [hwj, hwbj0], hwbi⟩, hwj]
        unfold wbar2 at hwbj0
        have : a * (1 - d) - 2 * (1 - d ^ 2) * I i.other - 0 + d * wEC4 a d I i = 0 := by linarith
        rw [this, zero_div]
  · rintro ⟨h1, h2⟩
    have hwi : wEC4 a d I i = 0 := by
      unfold wEC4; rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1])]
    have hwj : wEC4 a d I i.other = 0 := by
      unfold wEC4; rw [hoth, if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1])]
    have hsum_le : a - 2 * (I i + d * I i.other) ≤ 0 := by
      unfold Ibar at h1 h2
      have h4i : a * (2 + d) / (1 + d) ≤ 4 * I i + 2 * d * I i.other := by linarith
      have h4j : a * (2 + d) / (1 + d) ≤ 4 * I i.other + 2 * d * I i := by linarith
      have hid : (4 - d ^ 2) * (2 * (I i + d * I i.other)) =
          (2 - d ^ 2) * (4 * I i + 2 * d * I i.other) + d * (4 * I i.other + 2 * d * I i) := by ring
      have hid2 : (2 - d ^ 2) * (a * (2 + d) / (1 + d)) + d * (a * (2 + d) / (1 + d)) =
          (4 - d ^ 2) * a := by field_simp [h1p.ne']; ring
      have hmul : (4 - d ^ 2) * a ≤ (4 - d ^ 2) * (2 * (I i + d * I i.other)) := by
        have := mul_le_mul_of_nonneg_left h4i h2d2.le
        have := mul_le_mul_of_nonneg_left h4j hd0
        linarith
      nlinarith
    refine ⟨hwi, ?_⟩
    unfold q2Star q2EC2; rw [hwi, hwj]; unfold wbar2 what2
    by_cases hc : 0 ≤ a * (1 - d) - 2 * (1 - d ^ 2) * I i + d * 0 ∧
        0 ≤ a * (1 - d) - 2 * (1 - d ^ 2) * I i.other + d * 0
    · have hcomb : (a * (1 - d) - 2 * (1 - d ^ 2) * I i) + d * (a * (1 - d) - 2 * (1 - d ^ 2) * I i.other) =
          (1 - d ^ 2) * (a - 2 * (I i + d * I i.other)) := by ring
      have h0 : a * (1 - d) - 2 * (1 - d ^ 2) * I i = 0 := by nlinarith
      rw [if_pos hc]; simp only [mul_zero, add_zero, sub_zero, h0, zero_div]
    · rw [if_neg hc]
      by_cases hc2 : 0 ≤ a - 2 * (I i + d * I i.other) ∧
          a * (1 - d) - 2 * (1 - d ^ 2) * I i.other + d * 0 < 0
      · rw [if_pos hc2]; linarith
      · rw [if_neg hc2]
  · rintro ⟨h1, h2, h3⟩
    have hbar : Ibar a d (I i) ≤ I i.other := hbar_le_hat h1 h2
    have hwi : wEC4 a d I i = 0 := by
      unfold wEC4
      rw [if_neg (fun h => by linarith [h.2]), if_neg (fun h => by linarith [h.2.2]),
        if_neg (fun h => by linarith [h.2.2])]
    have hwj : wEC4 a d I i.other = 0 := by
      unfold wEC4; rw [hoth]
      rw [if_neg (fun h => by linarith [h.1]), if_neg (fun h => by linarith [h.1]),
        if_neg (fun h => by linarith [h.1])]
    have hgt : I i < I i.other := by unfold Ibar at h1 hbar; nlinarith
    have hsum1 : a - 2 * (I i + d * I i.other) ≤ 0 := by linarith
    have hsum2 : a - 2 * (I i.other + d * I i) ≤ 0 := by nlinarith
    have hq_zero : ∀ (x y : ℝ), a - 2 * (x + d * y) ≤ 0 →
        (if (0 : ℝ) ≤ wbar2 a d x 0 ∧ 0 ≤ wbar2 a d y 0 then
          (a * (1 - d) - 2 * (1 - d ^ 2) * x - 0 + d * 0) / (2 * (1 - d ^ 2))
        else if 0 ≤ what2 a d x y ∧ wbar2 a d y 0 < 0 then (a - 0 - 2 * (x + d * y)) / 2 else 0) = 0 := by
      intro x y hle; unfold wbar2 what2
      by_cases hc : 0 ≤ a * (1 - d) - 2 * (1 - d ^ 2) * x + d * 0 ∧
          0 ≤ a * (1 - d) - 2 * (1 - d ^ 2) * y + d * 0
      · have hcomb : (a * (1 - d) - 2 * (1 - d ^ 2) * x) + d * (a * (1 - d) - 2 * (1 - d ^ 2) * y) =
            (1 - d ^ 2) * (a - 2 * (x + d * y)) := by ring
        have h0 : a * (1 - d) - 2 * (1 - d ^ 2) * x = 0 := by nlinarith
        rw [if_pos hc]; simp only [mul_zero, add_zero, sub_zero, h0, zero_div]
      · rw [if_neg hc]
        by_cases hc2 : 0 ≤ a - 2 * (x + d * y) ∧ a * (1 - d) - 2 * (1 - d ^ 2) * y + d * 0 < 0
        · rw [if_pos hc2]; linarith
        · rw [if_neg hc2]
    refine ⟨hwi, ?_, hwj, ?_⟩
    · unfold q2Star q2EC2; rw [hwi, hwj]; exact hq_zero (I i) (I i.other) hsum1
    · unfold q2Star q2EC2; rw [hoth, hwi, hwj]; exact hq_zero (I i.other) (I i) hsum2

/-- Partition of `ℝ²` into the 6 mutually exclusive period-2 regimes. -/
lemma classify_inv (a d : ℝ) (I : Product → ℝ) :
    (I .A < Ibar a d (I .B) ∧ I .B < Ibar a d (I .A)) ∨
    (I .A < Ibar a d (I .B) ∧ Ibar a d (I .A) ≤ I .B ∧ I .B < Ihat a d (I .A)) ∨
    (I .A < Ibar a d (I .B) ∧ Ihat a d (I .A) ≤ I .B ∧ 2 * d * I .B < a - 2 * I .A) ∨
    (I .B < Ibar a d (I .A) ∧ Ibar a d (I .B) ≤ I .A ∧ I .A < Ihat a d (I .B)) ∨
    (I .B < Ibar a d (I .A) ∧ Ihat a d (I .B) ≤ I .A ∧ 2 * d * I .A < a - 2 * I .B) ∨
    ((Ibar a d (I .B) ≤ I .A ∧ Ibar a d (I .A) ≤ I .B) ∨
      (I .A < Ibar a d (I .B) ∧ Ihat a d (I .A) ≤ I .B ∧ a - 2 * I .A ≤ 2 * d * I .B) ∨
      (I .B < Ibar a d (I .A) ∧ Ihat a d (I .B) ≤ I .A ∧ a - 2 * I .B ≤ 2 * d * I .A)) := by
  by_cases hA : I .A < Ibar a d (I .B)
  · by_cases hB : I .B < Ibar a d (I .A)
    · exact Or.inl ⟨hA, hB⟩
    · by_cases hH : I .B < Ihat a d (I .A)
      · exact Or.inr (Or.inl ⟨hA, not_lt.mp hB, hH⟩)
      · by_cases hT : 2 * d * I .B < a - 2 * I .A
        · exact Or.inr (Or.inr (Or.inl ⟨hA, not_lt.mp hH, hT⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA, not_lt.mp hH, not_lt.mp hT⟩))))))
  · by_cases hB : I .B < Ibar a d (I .A)
    · by_cases hH : I .A < Ihat a d (I .B)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, not_lt.mp hA, hH⟩)))
      · by_cases hT : 2 * d * I .A < a - 2 * I .B
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hB, not_lt.mp hH, hT⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hB, not_lt.mp hH, not_lt.mp hT⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨not_lt.mp hA, not_lt.mp hB⟩)))))

lemma R2Star_eq_R4_add_quad (a : ℝ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (I : Product → ℝ) :
    R2Star a d I = R4 a d (I .A) (I .B) +
      q2Star a d I .A ^ 2 + q2Star a d I .B ^ 2 + 2 * d * q2Star a d I .A * q2Star a d I .B := by
  have hA := eval_wEC4_q2Star a hd0 hd1 I .A
  have hB := eval_wEC4_q2Star a hd0 hd1 I .B
  simp only [Product.other] at hA hB
  have h1p : 0 < 1 + d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  rcases classify_inv a d I with h | h | h | h | h | h
  · rcases hA.1 h with ⟨hwA, hqA⟩; rcases hB.1 ⟨h.2, h.1⟩ with ⟨hwB, hqB⟩
    unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]
    rw [hwA, hwB, hqA, hqB]; unfold q1Lin Ibar; field_simp [h1p.ne', h4d2.ne']; ring
  · rcases hA.2.1 h with ⟨hdpos, hwA, hqA, hwB, hqB⟩
    unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]
    rw [hwA, hwB, hqA, hqB]; field_simp [hdpos.ne']; ring
  · rcases hA.2.2.1 h with ⟨_, hwA, hqA, hwB, hqB⟩
    unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]
    rw [hwA, hwB, hqA, hqB]; ring
  · rcases hB.2.1 h with ⟨hdpos, hwB, hqB, hwA, hqA⟩
    unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]
    rw [hwA, hwB, hqA, hqB]; field_simp [hdpos.ne']; ring
  · rcases hB.2.2.1 h with ⟨_, hwB, hqB, hwA, hqA⟩
    unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]
    rw [hwA, hwB, hqA, hqB]; ring
  · rcases h with h4 | h4A | h4B
    · rcases hA.2.2.2.1 h4 with ⟨hwA, hqA⟩; rcases hB.2.2.2.1 ⟨h4.2, h4.1⟩ with ⟨hwB, hqB⟩
      unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]; rw [hwA, hwB, hqA, hqB]; ring
    · rcases hA.2.2.2.2 h4A with ⟨hwA, hqA, hwB, hqB⟩
      unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]; rw [hwA, hwB, hqA, hqB]; ring
    · rcases hB.2.2.2.2 h4B with ⟨hwB, hqB, hwA, hqA⟩
      unfold R2Star resellerProfit2 marketPrice R4; simp only [Product.other]; rw [hwA, hwB, hqA, hqB]; ring

lemma reg2_quad_le {a d x y : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hx : x < Ibar a d y) (hbar : Ibar a d x ≤ y) (hhat : y < Ihat a d x) :
    ((a - 2 * d * x - 2 * y) / (2 * d)) ^ 2 ≤
      q1Lin a d x y ^ 2 + q1Lin a d y x ^ 2 + 2 * d * q1Lin a d x y * q1Lin a d y x := by
  rcases reg2_qA_pos hd0 hd1 hx hbar hhat with ⟨hdpos, hqpos⟩
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  set v := Ibar a d y - x
  set u := y - Ibar a d x
  have hu : 0 ≤ u := by simp only [u]; linarith
  have hq2_uv : (a - 2 * d * x - 2 * y) / (2 * d) = (2 * d * v - 2 * (2 - d ^ 2) * u) / (d * (4 - d ^ 2)) := by
    simp only [u, v]; unfold Ibar; field_simp [hdpos.ne', h1p.ne', h4d2.ne']; ring
  have hdv : (2 - d ^ 2) * u ≤ d * v := by
    have hqnn : 0 < (2 * d * v - 2 * (2 - d ^ 2) * u) / (d * (4 - d ^ 2)) := by
      rw [← hq2_uv]; positivity
    have := (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < d * (4 - d ^ 2))).mp hqnn
    linarith
  have hdiff : q1Lin a d x y ^ 2 + q1Lin a d y x ^ 2 + 2 * d * q1Lin a d x y * q1Lin a d y x -
      ((a - 2 * d * x - 2 * y) / (2 * d)) ^ 2 =
      4 * (1 - d ^ 2) * u * (4 * d * v - (4 - d ^ 2) * u) / (d ^ 2 * (4 - d ^ 2) ^ 2) := by
    rw [hq2_uv]
    have h1' : q1Lin a d x y = 2 * v / (4 - d ^ 2) := rfl
    have h2' : q1Lin a d y x = -2 * u / (4 - d ^ 2) := by unfold q1Lin; simp only [u]; ring
    rw [h1', h2']; field_simp [hdpos.ne', h4d2.ne']; ring
  have hfac : 0 ≤ 4 * d * v - (4 - d ^ 2) * u := by
    have : 0 < 4 - 3 * d ^ 2 := by nlinarith
    nlinarith
  have hnn : 0 ≤ 4 * (1 - d ^ 2) * u * (4 * d * v - (4 - d ^ 2) * u) / (d ^ 2 * (4 - d ^ 2) ^ 2) := by positivity
  linarith

lemma reg3_quad_le {a d x y : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ((a - 2 * (x + d * y)) / 4) ^ 2 ≤
      q1Lin a d x y ^ 2 + q1Lin a d y x ^ 2 + 2 * d * q1Lin a d x y * q1Lin a d y x := by
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  set v := Ibar a d y - x
  set u := y - Ibar a d x
  have hq3_uv : (a - 2 * (x + d * y)) / 4 = ((2 - d ^ 2) * v - d * u) / (4 - d ^ 2) := by
    simp only [u, v]; unfold Ibar; field_simp [h1p.ne', h4d2.ne']; ring
  have hdiff : q1Lin a d x y ^ 2 + q1Lin a d y x ^ 2 + 2 * d * q1Lin a d x y * q1Lin a d y x -
      ((a - 2 * (x + d * y)) / 4) ^ 2 =
      (((4 - d ^ 2) * u - d * (2 + d ^ 2) * v) ^ 2 + 12 * d ^ 2 * (1 - d ^ 2) * v ^ 2) /
        (4 - d ^ 2) ^ 3 := by
    rw [hq3_uv]
    have h1' : q1Lin a d x y = 2 * v / (4 - d ^ 2) := rfl
    have h2' : q1Lin a d y x = -2 * u / (4 - d ^ 2) := by unfold q1Lin; simp only [u]; ring
    rw [h1', h2']; field_simp [h4d2.ne']; ring
  have hnn : 0 ≤ (((4 - d ^ 2) * u - d * (2 + d ^ 2) * v) ^ 2 + 12 * d ^ 2 * (1 - d ^ 2) * v ^ 2) /
      (4 - d ^ 2) ^ 3 := by positivity
  linarith

/-- **Nuclear Upper Bound**: `R2Star a d I ≤ R1Quad a d (I .A) (I .B)` everywhere. -/
lemma R2Star_le_R1Quad (a : ℝ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (I : Product → ℝ) :
    R2Star a d I ≤ R1Quad a d (I .A) (I .B) := by
  rw [R2Star_eq_R4_add_quad a hd0 hd1 I]; unfold R1Quad
  have hA := eval_wEC4_q2Star a hd0 hd1 I .A
  have hB := eval_wEC4_q2Star a hd0 hd1 I .B
  simp only [Product.other] at hA hB
  have hreg4 : 0 ≤ q1Lin a d (I .A) (I .B) ^ 2 + q1Lin a d (I .B) (I .A) ^ 2 +
      2 * d * q1Lin a d (I .A) (I .B) * q1Lin a d (I .B) (I .A) := by
    have : 0 < 1 - d ^ 2 := by nlinarith
    have hid : q1Lin a d (I .A) (I .B) ^ 2 + q1Lin a d (I .B) (I .A) ^ 2 +
        2 * d * q1Lin a d (I .A) (I .B) * q1Lin a d (I .B) (I .A) =
        (q1Lin a d (I .A) (I .B) + d * q1Lin a d (I .B) (I .A)) ^ 2 +
          (1 - d ^ 2) * q1Lin a d (I .B) (I .A) ^ 2 := by ring
    rw [hid]; positivity
  rcases classify_inv a d I with h | h | h | h | h | h
  · rw [(hA.1 h).2, (hB.1 ⟨h.2, h.1⟩).2]
  · rcases hA.2.1 h with ⟨_, _, hqA, _, hqB⟩
    rw [hqA, hqB]; linarith [reg2_quad_le hd0 hd1 h.1 h.2.1 h.2.2]
  · rcases hA.2.2.1 h with ⟨_, _, hqA, _, hqB⟩
    rw [hqA, hqB]; linarith [reg3_quad_le (a := a) (x := I .A) (y := I .B) hd0 hd1]
  · rcases hB.2.1 h with ⟨_, _, hqB, _, hqA⟩
    rw [hqA, hqB]; linarith [reg2_quad_le hd0 hd1 h.1 h.2.1 h.2.2]
  · rcases hB.2.2.1 h with ⟨_, _, hqB, _, hqA⟩
    rw [hqA, hqB]; linarith [reg3_quad_le (a := a) (x := I .B) (y := I .A) hd0 hd1]
  · rcases h with h4 | h4A | h4B
    · rw [(hA.2.2.2.1 h4).2, (hB.2.2.2.1 ⟨h4.2, h4.1⟩).2]; linarith
    · rcases hA.2.2.2.2 h4A with ⟨_, hqA, _, hqB⟩; rw [hqA, hqB]; linarith
    · rcases hB.2.2.2.2 h4B with ⟨_, hqB, _, hqA⟩; rw [hqA, hqB]; linarith

lemma R2Star_eq_R1Quad_on_reg1 (a : ℝ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {I : Product → ℝ} (hA : I .A ≤ Ibar a d (I .B)) (hB : I .B ≤ Ibar a d (I .A)) :
    R2Star a d I = R1Quad a d (I .A) (I .B) := by
  rw [R2Star_eq_R4_add_quad a hd0 hd1 I]; unfold R1Quad
  have hspecA := eval_wEC4_q2Star a hd0 hd1 I .A
  have hspecB := eval_wEC4_q2Star a hd0 hd1 I .B
  simp only [Product.other] at hspecA hspecB
  have h1p : 0 < 1 + d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have hbdry : ∀ (i : Product), I i < Ibar a d (I i.other) → I i.other = Ibar a d (I i) →
      q2Star a d I i = q1Lin a d (I i) (I i.other) ∧ q2Star a d I i.other = 0 := by
    intro i hlt heq
    have hsp := eval_wEC4_q2Star a hd0 hd1 I i
    rcases eq_or_lt_of_le hd0 with rfl | hdpos
    · have h3 : I i < Ibar a 0 (I i.other) ∧ Ihat a 0 (I i) ≤ I i.other ∧ 2 * 0 * I i.other < a - 2 * I i := by
        unfold Ibar at hlt heq ⊢; unfold Ihat; exact ⟨by linarith, by linarith, by linarith⟩
      rcases hsp.2.2.1 h3 with ⟨_, _, hqi, _, hqj⟩
      exact ⟨by rw [hqi]; unfold q1Lin Ibar; ring, hqj⟩
    · have hhat := (Ibar_le_Ihat_of_lt hd0 hd1 (Ibar_lt_half hd0 hd1 hlt heq.ge)).2 hdpos
      rcases hsp.2.1 ⟨hlt, heq.ge, by linarith⟩ with ⟨_, _, hqi, _, hqj⟩
      refine ⟨?_, hqj⟩
      rw [hqi, heq]; unfold q1Lin Ibar; field_simp [hdpos.ne', h1p.ne', h4d2.ne']; ring
  rcases eq_or_lt_of_le hA with hAeq | hAlt
  · rcases eq_or_lt_of_le hB with hBeq | hBlt
    · rw [(hspecA.2.2.2.1 ⟨hAeq.ge, hBeq.ge⟩).2, (hspecB.2.2.2.1 ⟨hBeq.ge, hAeq.ge⟩).2]
      have h1 : q1Lin a d (I .A) (I .B) = 0 := by unfold q1Lin; rw [hAeq]; ring
      have h2 : q1Lin a d (I .B) (I .A) = 0 := by unfold q1Lin; rw [hBeq]; ring
      rw [h1, h2]
    · rcases hbdry .B hBlt hAeq with ⟨hqB, hqA⟩
      simp only [Product.other] at hqA hqB
      have h1 : q1Lin a d (I .A) (I .B) = 0 := by unfold q1Lin; rw [hAeq]; ring
      rw [hqA, hqB, h1]
  · rcases eq_or_lt_of_le hB with hBeq | hBlt
    · rcases hbdry .A hAlt hBeq with ⟨hqA, hqB⟩
      simp only [Product.other] at hqA hqB
      have h2 : q1Lin a d (I .B) (I .A) = 0 := by unfold q1Lin; rw [hBeq]; ring
      rw [hqA, hqB, h2]
    · rw [(hspecA.1 ⟨hAlt, hBlt⟩).2, (hspecB.1 ⟨hBlt, hAlt⟩).2]

lemma q2Star_eq_minmax (a : ℝ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (I : Product → ℝ) (i : Product) :
    q2Star a d I i =
      if d = 0 then max 0 ((a - 2 * I i) / 4)
      else max 0 (min (q1Lin a d (I i) (I i.other))
        (max ((a - 2 * d * I i - 2 * I i.other) / (2 * d))
          ((a - 2 * (I i + d * I i.other)) / 4))) := by
  have hspec := eval_wEC4_q2Star a hd0 hd1 I i
  have hspec_o := eval_wEC4_q2Star a hd0 hd1 I i.other
  have hoth : i.other.other = i := by cases i <;> rfl
  rw [hoth] at hspec_o
  have h1p : 0 < 1 + d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h2d2 : 0 < 2 - d ^ 2 := by nlinarith
  split_ifs with hd
  · subst hd
    by_cases h1 : I i < a / 2
    · by_cases h2 : I i.other < a / 2
      · rw [(hspec.1 ⟨by unfold Ibar; linarith, by unfold Ibar; linarith⟩).2]
        unfold q1Lin Ibar; rw [max_eq_right (by linarith)]; ring
      · rw [(hspec.2.2.1 ⟨by unfold Ibar; linarith, by unfold Ihat; linarith, by linarith⟩).2.2.1]
        rw [max_eq_right (by linarith)]; ring
    · have hq0 : q2Star a 0 I i = 0 := by
        by_cases h2 : I i.other < a / 2
        · exact (hspec_o.2.2.1 ⟨by unfold Ibar; linarith, by unfold Ihat; linarith, by linarith⟩).2.2.2.2
        · exact (hspec.2.2.2.1 ⟨by unfold Ibar; linarith, by unfold Ibar; linarith⟩).2
      rw [hq0, max_eq_left (by linarith)]
  · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
    set v := Ibar a d (I i.other) - I i
    set u := I i.other - Ibar a d (I i)
    have hq2_eq : (a - 2 * d * I i - 2 * I i.other) / (2 * d) =
        (2 * d * v - 2 * (2 - d ^ 2) * u) / (d * (4 - d ^ 2)) := by
      simp only [u, v]; unfold Ibar; field_simp [hdpos.ne', h1p.ne', h4d2.ne']; ring
    have hq3_eq : (a - 2 * (I i + d * I i.other)) / 4 = ((2 - d ^ 2) * v - d * u) / (4 - d ^ 2) := by
      simp only [u, v]; unfold Ibar; field_simp [h1p.ne', h4d2.ne']; ring
    have hq3_sub_q2 : ((a - 2 * (I i + d * I i.other)) / 4) -
        ((a - 2 * d * I i - 2 * I i.other) / (2 * d)) =
        (2 * (2 - d ^ 2) * I i.other - (a * (2 - d) - 2 * d * I i)) / (4 * d) := by
      field_simp [hdpos.ne']; ring
    by_cases h1 : I i < Ibar a d (I i.other)
    · by_cases h2 : I i.other < Ibar a d (I i)
      · rw [(hspec.1 ⟨h1, h2⟩).2]
        have hq1_nn : 0 ≤ q1Lin a d (I i) (I i.other) := by unfold q1Lin; exact div_nonneg (by linarith) h4d2.le
        have hq1_le_q2 : q1Lin a d (I i) (I i.other) ≤ (a - 2 * d * I i - 2 * I i.other) / (2 * d) := by
          rw [hq2_eq]; unfold q1Lin
          have : (2 * d * v - 2 * (2 - d ^ 2) * u) / (d * (4 - d ^ 2)) - 2 * v / (4 - d ^ 2) =
              -(2 * (2 - d ^ 2) * u) / (d * (4 - d ^ 2)) := by field_simp [hdpos.ne', h4d2.ne']; ring
          have : 0 ≤ -(2 * (2 - d ^ 2) * u) / (d * (4 - d ^ 2)) :=
            div_nonneg (by nlinarith [show u < 0 by simp only [u]; linarith]) (by positivity)
          linarith
        rw [min_eq_left (le_trans hq1_le_q2 (le_max_left _ _)), max_eq_right hq1_nn]
      · push Not at h2
        by_cases h3 : I i.other < Ihat a d (I i)
        · rw [(hspec.2.1 ⟨h1, h2, h3⟩).2.2.1]
          have hqpos := (reg2_qA_pos hd0 hd1 h1 h2 h3).2
          have hhat : 2 * (2 - d ^ 2) * I i.other < a * (2 - d) - 2 * d * I i := by
            unfold Ihat at h3; linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (2 - d ^ 2))).mp h3]
          have hq3_le_q2 : (a - 2 * (I i + d * I i.other)) / 4 ≤ (a - 2 * d * I i - 2 * I i.other) / (2 * d) := by
            have : (2 * (2 - d ^ 2) * I i.other - (a * (2 - d) - 2 * d * I i)) / (4 * d) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
            linarith
          have hq2_le_q1 : (a - 2 * d * I i - 2 * I i.other) / (2 * d) ≤ q1Lin a d (I i) (I i.other) := by
            rw [hq2_eq]; unfold q1Lin
            have : 2 * v / (4 - d ^ 2) - (2 * d * v - 2 * (2 - d ^ 2) * u) / (d * (4 - d ^ 2)) =
                2 * (2 - d ^ 2) * u / (d * (4 - d ^ 2)) := by field_simp [hdpos.ne', h4d2.ne']; ring
            have : 0 ≤ 2 * (2 - d ^ 2) * u / (d * (4 - d ^ 2)) :=
              div_nonneg (by nlinarith [show 0 ≤ u by simp only [u]; linarith]) (by positivity)
            linarith
          rw [max_eq_left hq3_le_q2, min_eq_right hq2_le_q1, max_eq_right (by positivity)]
        · push Not at h3
          have hhat : a * (2 - d) - 2 * d * I i ≤ 2 * (2 - d ^ 2) * I i.other := by
            unfold Ihat at h3; linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (2 - d ^ 2))).mp h3]
          have hq2_le_q3 : (a - 2 * d * I i - 2 * I i.other) / (2 * d) ≤ (a - 2 * (I i + d * I i.other)) / 4 := by
            have : 0 ≤ (2 * (2 - d ^ 2) * I i.other - (a * (2 - d) - 2 * d * I i)) / (4 * d) :=
              div_nonneg (by linarith) (by positivity)
            linarith
          have hq3_le_q1 : (a - 2 * (I i + d * I i.other)) / 4 ≤ q1Lin a d (I i) (I i.other) := by
            rw [hq3_eq]; unfold q1Lin
            have : 2 * v / (4 - d ^ 2) - ((2 - d ^ 2) * v - d * u) / (4 - d ^ 2) =
                (d ^ 2 * v + d * u) / (4 - d ^ 2) := by ring
            have hv : 0 < v := by simp only [v]; linarith
            have hu : 0 ≤ u := by simp only [u]; linarith
            have : 0 ≤ (d ^ 2 * v + d * u) / (4 - d ^ 2) := by positivity
            linarith
          rw [max_eq_right hq2_le_q3, min_eq_right hq3_le_q1]
          by_cases h4 : 2 * d * I i.other < a - 2 * I i
          · rw [(hspec.2.2.1 ⟨h1, h3, h4⟩).2.2.1, max_eq_right (by linarith)]
          · push Not at h4
            rw [(hspec.2.2.2.2 ⟨h1, h3, h4⟩).2.1, max_eq_left (by linarith)]
    · push Not at h1
      have hq0 : q2Star a d I i = 0 := by
        by_cases hB : I i.other < Ibar a d (I i)
        · by_cases hH : I i < Ihat a d (I i.other)
          · exact (hspec_o.2.1 ⟨hB, h1, hH⟩).2.2.2.2
          · push Not at hH
            by_cases hT : 2 * d * I i < a - 2 * I i.other
            · exact (hspec_o.2.2.1 ⟨hB, hH, hT⟩).2.2.2.2
            · exact (hspec_o.2.2.2.2 ⟨hB, hH, not_lt.mp hT⟩).2.2.2
        · exact (hspec.2.2.2.1 ⟨h1, not_lt.mp hB⟩).2
      rw [hq0]; symm; apply max_eq_left
      exact le_trans (min_le_left _ _) (by unfold q1Lin; exact div_nonpos_of_nonpos_of_nonneg (by linarith) h4d2.le)

lemma continuous_R2Star_pair (a : ℝ) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Continuous (fun p : ℝ × ℝ => R2Star a d (pair p.1 p.2)) := by
  have heq : (fun p : ℝ × ℝ => R2Star a d (pair p.1 p.2)) =
      (fun p : ℝ × ℝ => R4 a d p.1 p.2 + q2Star a d (pair p.1 p.2) .A ^ 2 +
        q2Star a d (pair p.1 p.2) .B ^ 2 +
        2 * d * q2Star a d (pair p.1 p.2) .A * q2Star a d (pair p.1 p.2) .B) :=
    funext fun p => R2Star_eq_R4_add_quad a hd0 hd1 (pair p.1 p.2)
  rw [heq]
  have hcontA : Continuous (fun p : ℝ × ℝ => q2Star a d (pair p.1 p.2) .A) := by
    rw [show (fun p : ℝ × ℝ => q2Star a d (pair p.1 p.2) .A) = _ from
      funext fun p => q2Star_eq_minmax a hd0 hd1 (pair p.1 p.2) .A]
    by_cases hd : d = 0
    · simp only [if_pos hd, pair]; fun_prop
    · simp only [if_neg hd, pair, Product.other]; unfold q1Lin Ibar; fun_prop
  have hcontB : Continuous (fun p : ℝ × ℝ => q2Star a d (pair p.1 p.2) .B) := by
    rw [show (fun p : ℝ × ℝ => q2Star a d (pair p.1 p.2) .B) = _ from
      funext fun p => q2Star_eq_minmax a hd0 hd1 (pair p.1 p.2) .B]
    by_cases hd : d = 0
    · simp only [if_pos hd, pair]; fun_prop
    · simp only [if_neg hd, pair, Product.other]; unfold q1Lin Ibar; fun_prop
  unfold R4; fun_prop

/-! ### 3. Quadratic structure of `G1Quad`, global maximizer existence, and KKT -/

noncomputable def Lcoef (a d : ℝ) : ℝ := a * (3 - d) * (1 - d) / (2 - d) ^ 2
noncomputable def Ccoef (d : ℝ) : ℝ := (1 - d ^ 2) * (12 - d ^ 2) / (4 - d ^ 2) ^ 2
noncomputable def Mcoef (d : ℝ) : ℝ := 2 * d * (1 - d ^ 2) * (8 - d ^ 2) / (4 - d ^ 2) ^ 2
noncomputable def GActual (a d h : ℝ) (w1 I : Product → ℝ) : ℝ :=
  R2Star a d I - (w1 .A + h) * I .A - (w1 .B + h) * I .B
noncomputable def G1Quad (a d h wA wB IA IB : ℝ) : ℝ :=
  R1Quad a d IA IB - (wA + h) * IA - (wB + h) * IB
noncomputable def invSingle (a d h w : ℝ) : ℝ :=
  (2 + d) ^ 2 * (a * (3 - d) * (1 - d) - (2 - d) ^ 2 * (h + w)) / (2 * (12 - d ^ 2) * (1 - d ^ 2))

lemma R1Quad_sub_zero (a d IA IB : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    R1Quad a d IA IB - R1Quad a d 0 0 =
      Lcoef a d * (IA + IB) - Ccoef d * (IA ^ 2 + IB ^ 2) - Mcoef d * IA * IB := by
  have h1p : 1 + d ≠ 0 := by linarith
  have h2m : 2 - d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  unfold R1Quad R4 q1Lin Ibar Lcoef Ccoef Mcoef; field_simp; ring

lemma G1Quad_taylor (a d h wA wB x y x0 y0 : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    G1Quad a d h wA wB x y - G1Quad a d h wA wB x0 y0 =
      (Lcoef a d - (wA + h) - 2 * Ccoef d * x0 - Mcoef d * y0) * (x - x0) +
      (Lcoef a d - (wB + h) - 2 * Ccoef d * y0 - Mcoef d * x0) * (y - y0) -
      (Ccoef d * ((x - x0) ^ 2 + (y - y0) ^ 2) + Mcoef d * (x - x0) * (y - y0)) := by
  unfold G1Quad
  linear_combination R1Quad_sub_zero a d x y hd0 hd1 - R1Quad_sub_zero a d x0 y0 hd0 hd1

lemma quad_form_pos {d u v : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hne : u ≠ 0 ∨ v ≠ 0) :
    0 < Ccoef d * (u ^ 2 + v ^ 2) + Mcoef d * u * v := by
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h2p : 0 < 2 + d := by linarith
  have h3p : 0 < 3 + d := by linarith
  have h8d : 0 < 8 - d ^ 2 := by nlinarith
  have h2cm : 2 * Ccoef d - Mcoef d = 2 * (1 - d ^ 2) * (3 + d) / (2 + d) ^ 2 := by
    unfold Ccoef Mcoef; field_simp [h4d2.ne', h2p.ne']; ring
  have hMnn : 0 ≤ Mcoef d := by unfold Mcoef; positivity
  have h2cm_pos : 0 < 2 * Ccoef d - Mcoef d := by rw [h2cm]; positivity
  have hsum : 0 < u ^ 2 + v ^ 2 := by
    rcases hne with hu | hv
    · linarith [sq_pos_of_ne_zero hu, sq_nonneg v]
    · linarith [sq_nonneg u, sq_pos_of_ne_zero hv]
  have hid : Ccoef d * (u ^ 2 + v ^ 2) + Mcoef d * u * v =
      (2 * Ccoef d - Mcoef d) / 2 * (u ^ 2 + v ^ 2) + Mcoef d / 2 * (u + v) ^ 2 := by ring
  rw [hid]
  linarith [show 0 < (2 * Ccoef d - Mcoef d) / 2 * (u ^ 2 + v ^ 2) by positivity,
    show 0 ≤ Mcoef d / 2 * (u + v) ^ 2 by positivity]

lemma R1Quad_lt_zero_outside {a d IA IB : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hIA : 0 ≤ IA) (hIB : 0 ≤ IB) (hbig : 5 * a / 4 < IA ∨ 5 * a / 4 < IB) :
    R1Quad a d IA IB < R1Quad a d 0 0 := by
  rw [← sub_neg, R1Quad_sub_zero a d IA IB hd0 hd1]
  have h1m : 0 < 1 - d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have hC : 0 < Ccoef d := by
    unfold Ccoef
    have : 0 < 12 - d ^ 2 := by nlinarith
    positivity
  have hM : 0 ≤ Mcoef d := by
    unfold Mcoef
    have : 0 < 8 - d ^ 2 := by nlinarith
    positivity
  have hCL : Ccoef d * a - Lcoef a d = 4 * a * d * (1 - d) / (4 - d ^ 2) ^ 2 := by
    unfold Ccoef Lcoef; field_simp [h4d2.ne', (show 2 - d ≠ 0 by linarith)]; ring
  have hL_le : Lcoef a d ≤ Ccoef d * a := by
    linarith [show 0 ≤ 4 * a * d * (1 - d) / (4 - d ^ 2) ^ 2 by positivity]
  have hbound : Lcoef a d * (IA + IB) - Ccoef d * (IA ^ 2 + IB ^ 2) - Mcoef d * IA * IB ≤
      Ccoef d * (IA * (a - IA) + IB * (a - IB)) := by
    have h1 := mul_le_mul_of_nonneg_right hL_le (add_nonneg hIA hIB)
    have h2 := mul_nonneg hM (mul_nonneg hIA hIB)
    linarith
  have h1 : IA * (a - IA) ≤ a ^ 2 / 4 := by nlinarith [sq_nonneg (IA - a / 2)]
  have h2 : IB * (a - IB) ≤ a ^ 2 / 4 := by nlinarith [sq_nonneg (IB - a / 2)]
  rcases hbig with hA | hB
  · have : IA * (a - IA) < -(a ^ 2 / 4) := by nlinarith
    have : Ccoef d * (IA * (a - IA) + IB * (a - IB)) < 0 := mul_neg_of_pos_of_neg hC (by linarith)
    linarith
  · have : IB * (a - IB) < -(a ^ 2 / 4) := by nlinarith
    have : Ccoef d * (IA * (a - IA) + IB * (a - IB)) < 0 := mul_neg_of_pos_of_neg hC (by linarith)
    linarith

lemma GActual_zero_eq {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (w1 : Product → ℝ) :
    GActual a d h w1 (pair 0 0) = R1Quad a d 0 0 := by
  have h1p : 0 < 1 + d := by linarith
  have h2p : 0 < 2 + d := by linarith
  have hIbar0 : 0 ≤ Ibar a d 0 := by unfold Ibar; simp only [mul_zero, sub_zero]; positivity
  unfold GActual
  rw [R2Star_eq_R1Quad_on_reg1 a hd0 hd1 hIbar0 hIbar0]
  simp only [pair]; ring

lemma exists_GActual_max {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh0 : 0 ≤ h)
    {w1 : Product → ℝ} (hw1 : Nonneg w1) :
    ∃ I : Product → ℝ, Nonneg I ∧ ∀ J : Product → ℝ, Nonneg J →
      GActual a d h w1 J ≤ GActual a d h w1 I := by
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (5 * a / 4) ×ˢ Set.Icc (0 : ℝ) (5 * a / 4)
  have hcomp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hne : S.Nonempty := ⟨(0, 0), ⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  have hcont : Continuous (fun p : ℝ × ℝ => GActual a d h w1 (pair p.1 p.2)) := by
    have hR := continuous_R2Star_pair a hd0 hd1
    have h1 : Continuous (fun p : ℝ × ℝ => (w1 .A + h) * p.1) := continuous_const.mul continuous_fst
    have h2 : Continuous (fun p : ℝ × ℝ => (w1 .B + h) * p.2) := continuous_const.mul continuous_snd
    exact (hR.sub h1).sub h2
  rcases hcomp.exists_isMaxOn hne hcont.continuousOn with ⟨⟨x, y⟩, hxyS, hmax⟩
  refine ⟨pair x y, fun i => by cases i <;> simp only [pair] <;> [exact hxyS.1.1; exact hxyS.2.1], ?_⟩
  intro J hJ
  by_cases hin : J .A ≤ 5 * a / 4 ∧ J .B ≤ 5 * a / 4
  · have hle := hmax (show ((J .A, J .B) : ℝ × ℝ) ∈ S from ⟨⟨hJ .A, hin.1⟩, ⟨hJ .B, hin.2⟩⟩)
    change GActual a d h w1 (pair (J .A) (J .B)) ≤ GActual a d h w1 (pair x y) at hle
    rwa [show pair (J .A) (J .B) = J from funext fun i => by cases i <;> rfl] at hle
  · have hbig : 5 * a / 4 < J .A ∨ 5 * a / 4 < J .B := by by_contra h'; push Not at h'; exact hin h'
    have h0le : R1Quad a d 0 0 ≤ GActual a d h w1 (pair x y) := by
      have hle := hmax (show ((0, 0) : ℝ × ℝ) ∈ S from ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩)
      change GActual a d h w1 (pair 0 0) ≤ GActual a d h w1 (pair x y) at hle
      linarith [GActual_zero_eq (h := h) ha hd0 hd1 w1]
    have hJle : GActual a d h w1 J ≤ R1Quad a d (J .A) (J .B) := by
      unfold GActual
      have h1 : 0 ≤ (w1 .A + h) * J .A := mul_nonneg (by linarith [hw1 .A]) (hJ .A)
      have h2 : 0 ≤ (w1 .B + h) * J .B := mul_nonneg (by linarith [hw1 .B]) (hJ .B)
      linarith [R2Star_le_R1Quad a hd0 hd1 J]
    linarith [R1Quad_lt_zero_outside ha hd0 hd1 (hJ .A) (hJ .B) hbig]

lemma max_inv_le {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh0 : 0 ≤ h)
    {w1 I : Product → ℝ} (hw1 : Nonneg w1) (hI : Nonneg I)
    (hmax : ∀ J : Product → ℝ, Nonneg J → GActual a d h w1 J ≤ GActual a d h w1 I) :
    I .A ≤ 5 * a / 4 ∧ I .B ≤ 5 * a / 4 := by
  by_contra hnot
  have hbig : 5 * a / 4 < I .A ∨ 5 * a / 4 < I .B := by by_contra h'; push Not at h'; exact hnot h'
  have h0le : R1Quad a d 0 0 ≤ GActual a d h w1 I := by
    rw [← GActual_zero_eq ha hd0 hd1 w1]
    exact hmax (pair 0 0) (fun i => by cases i <;> exact le_rfl)
  have hIle : GActual a d h w1 I ≤ R1Quad a d (I .A) (I .B) := by
    unfold GActual
    have h1 : 0 ≤ (w1 .A + h) * I .A := mul_nonneg (by linarith [hw1 .A]) (hI .A)
    have h2 : 0 ≤ (w1 .B + h) * I .B := mul_nonneg (by linarith [hw1 .B]) (hI .B)
    linarith [R2Star_le_R1Quad a hd0 hd1 I]
  linarith [R1Quad_lt_zero_outside ha hd0 hd1 (hI .A) (hI .B) hbig]

lemma grad_R1Quad_at_Ibar (a d IB : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Lcoef a d - 2 * Ccoef d * Ibar a d IB - Mcoef d * IB =
      d * (1 - d) * (a / 2 - (1 + d) * IB) / (4 - d ^ 2) := by
  have h1p : 1 + d ≠ 0 := by linarith
  have h2m : 2 - d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  unfold Lcoef Ccoef Mcoef Ibar; field_simp; ring

lemma grad_R1Quad_at_Ibar_le {a d y : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hy : 0 ≤ y) :
    Lcoef a d - 2 * Ccoef d * Ibar a d y - Mcoef d * y ≤ a * d * (1 - d) / (2 * (4 - d ^ 2)) := by
  rw [grad_R1Quad_at_Ibar a d y hd0 hd1]
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have hid : d * (1 - d) * (a / 2 - (1 + d) * y) / (4 - d ^ 2) - a * d * (1 - d) / (2 * (4 - d ^ 2)) =
      -(d * (1 - d ^ 2) * y / (4 - d ^ 2)) := by field_simp [h4d2.ne']; ring
  have hnn : 0 ≤ d * (1 - d ^ 2) * y / (4 - d ^ 2) := by positivity
  linarith

lemma Ibar_anti {a d x y : ℝ} (hd0 : 0 ≤ d) (h : x ≤ y) : Ibar a d y ≤ Ibar a d x := by
  unfold Ibar; nlinarith

lemma no_max_with_IB_ge_Ibar {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {w1 I : Product → ℝ} (hI : Nonneg I)
    (hwB : a * d * (1 - d) / (2 * (4 - d ^ 2)) < w1 .B + h)
    (hmax : ∀ J : Product → ℝ, Nonneg J → GActual a d h w1 J ≤ GActual a d h w1 I)
    (hAlt : I .A < Ibar a d (I .B)) :
    I .B < Ibar a d (I .A) := by
  by_contra hge; push Not at hge
  have h1p : 0 < 1 + d := by linarith
  have h2p : 0 < 2 + d := by linarith
  have hC : 0 < Ccoef d := by
    unfold Ccoef
    have : 0 < 1 - d ^ 2 := by nlinarith
    have : 0 < 12 - d ^ 2 := by nlinarith
    have : 0 < 4 - d ^ 2 := by nlinarith
    positivity
  have hIbarA_pos : 0 < Ibar a d (I .A) := by
    have hIA_lt : I .A < a * (2 + d) / (1 + d) / 4 := by
      have := Ibar_anti (a := a) hd0 (hI .B)
      unfold Ibar at this hAlt; linarith
    have hpos_m : 0 < a * (2 + d) / (1 + d) := by positivity
    unfold Ibar; nlinarith
  have hA_le_IbIb : I .A ≤ Ibar a d (Ibar a d (I .A)) := le_trans hAlt.le (Ibar_anti hd0 hge)
  have hgrad_neg : Lcoef a d - (w1 .B + h) - 2 * Ccoef d * Ibar a d (I .A) - Mcoef d * I .A < 0 := by
    linarith [grad_R1Quad_at_Ibar_le (a := a) hd0 hd1 (hI .A)]
  rcases eq_or_lt_of_le hge with hBeq | hBgt
  · set g := -(Lcoef a d - (w1 .B + h) - 2 * Ccoef d * Ibar a d (I .A) - Mcoef d * I .A)
    have hg : 0 < g := by simp only [g]; linarith
    set eps := min (Ibar a d (I .A) / 2) (g / (2 * Ccoef d))
    have heps_pos : 0 < eps := lt_min (by linarith) (by positivity)
    have heps1 : eps ≤ Ibar a d (I .A) / 2 := min_le_left _ _
    have heps2 : eps ≤ g / (2 * Ccoef d) := min_le_right _ _
    let J : Product → ℝ := pair (I .A) (Ibar a d (I .A) - eps)
    have hJ_nn : Nonneg J := fun i => by cases i <;> simp only [J, pair] <;> [exact hI .A; linarith]
    have hJ_reg1 : J .A ≤ Ibar a d (J .B) ∧ J .B ≤ Ibar a d (J .A) := by
      simp only [J, pair]
      exact ⟨le_trans hAlt.le (Ibar_anti hd0 (by linarith [hBeq])), by linarith⟩
    have hJ_eq : GActual a d h w1 J = G1Quad a d h (w1 .A) (w1 .B) (I .A) (Ibar a d (I .A) - eps) := by
      unfold GActual G1Quad; rw [R2Star_eq_R1Quad_on_reg1 a hd0 hd1 hJ_reg1.1 hJ_reg1.2]; rfl
    have hI_eq : GActual a d h w1 I = G1Quad a d h (w1 .A) (w1 .B) (I .A) (Ibar a d (I .A)) := by
      unfold GActual G1Quad; rw [R2Star_eq_R1Quad_on_reg1 a hd0 hd1 hAlt.le hBeq.symm.le, hBeq]
    have htay := G1Quad_taylor a d h (w1 .A) (w1 .B) (I .A) (Ibar a d (I .A) - eps) (I .A) (Ibar a d (I .A)) hd0 hd1
    have hCeps : Ccoef d * eps ≤ g / 2 := by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Ccoef d)).mp heps2]
    have hdiff_eq : G1Quad a d h (w1 .A) (w1 .B) (I .A) (Ibar a d (I .A) - eps) -
        G1Quad a d h (w1 .A) (w1 .B) (I .A) (Ibar a d (I .A)) = g * eps - Ccoef d * eps ^ 2 := by
      rw [htay]; simp only [g]; ring
    have hle := hmax J hJ_nn
    nlinarith
  · let J : Product → ℝ := pair (I .A) (Ibar a d (I .A))
    have hJ_nn : Nonneg J := fun i => by cases i <;> simp only [J, pair] <;> [exact hI .A; exact hIbarA_pos.le]
    have hJ_eq : GActual a d h w1 J = G1Quad a d h (w1 .A) (w1 .B) (I .A) (Ibar a d (I .A)) := by
      unfold GActual G1Quad; rw [R2Star_eq_R1Quad_on_reg1 a hd0 hd1 hA_le_IbIb le_rfl]; rfl
    have hI_le : GActual a d h w1 I ≤ G1Quad a d h (w1 .A) (w1 .B) (I .A) (I .B) := by
      unfold GActual G1Quad; linarith [R2Star_le_R1Quad a hd0 hd1 I]
    have htay := G1Quad_taylor a d h (w1 .A) (w1 .B) (I .A) (I .B) (I .A) (Ibar a d (I .A)) hd0 hd1
    have hqpos := quad_form_pos hd0 hd1 (u := 0) (v := I .B - Ibar a d (I .A)) (Or.inr (by linarith))
    have h1 : (Lcoef a d - (w1 .B + h) - 2 * Ccoef d * Ibar a d (I .A) - Mcoef d * I .A) *
        (I .B - Ibar a d (I .A)) < 0 := mul_neg_of_neg_of_pos hgrad_neg (by linarith)
    simp only [sub_self, mul_zero, zero_add] at htay
    linarith [hmax J hJ_nn]

lemma grad_at_invFOC (a d h wA wB : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Lcoef a d - (wA + h) - 2 * Ccoef d * invFOC a d h wA wB - Mcoef d * invFOC a d h wB wA = 0 := by
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h2m : 2 - d ≠ 0 := by linarith
  have h3m : 3 - d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  have h9d2 : 9 - d ^ 2 ≠ 0 := by nlinarith
  unfold Lcoef Ccoef Mcoef invFOC; field_simp; ring

lemma grad_at_invSingle (a d h w : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Lcoef a d - (w + h) - 2 * Ccoef d * invSingle a d h w = 0 := by
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h2m : 2 - d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  have h12d2 : 12 - d ^ 2 ≠ 0 := by nlinarith
  unfold Lcoef Ccoef invSingle; field_simp; ring

lemma grad_B_at_invSingle (a d h wA wB : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    Lcoef a d - (wB + h) - Mcoef d * invSingle a d h wA =
      2 * (9 - d ^ 2) * (1 - d ^ 2) / (12 - d ^ 2) * invFOC a d h wB wA := by
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h2m : 2 - d ≠ 0 := by linarith
  have h3m : 3 - d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  have h9d2 : 9 - d ^ 2 ≠ 0 := by nlinarith
  have h12d2 : 12 - d ^ 2 ≠ 0 := by nlinarith
  unfold Lcoef Mcoef invSingle invFOC; field_simp; ring

lemma unique_GActual_max_of_KKT {a d h : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {w1 : Product → ℝ} {x0 y0 : ℝ}
    (hregA : x0 ≤ Ibar a d y0) (hregB : y0 ≤ Ibar a d x0)
    (hgA_le : Lcoef a d - (w1 .A + h) - 2 * Ccoef d * x0 - Mcoef d * y0 ≤ 0)
    (hgB_le : Lcoef a d - (w1 .B + h) - 2 * Ccoef d * y0 - Mcoef d * x0 ≤ 0)
    (hcsA : (Lcoef a d - (w1 .A + h) - 2 * Ccoef d * x0 - Mcoef d * y0) * x0 = 0)
    (hcsB : (Lcoef a d - (w1 .B + h) - 2 * Ccoef d * y0 - Mcoef d * x0) * y0 = 0) :
    ∀ I : Product → ℝ, Nonneg I →
      GActual a d h w1 I ≤ GActual a d h w1 (pair x0 y0) ∧
      (GActual a d h w1 I = GActual a d h w1 (pair x0 y0) → I = pair x0 y0) := by
  intro I hI
  have h0eq : GActual a d h w1 (pair x0 y0) = G1Quad a d h (w1 .A) (w1 .B) x0 y0 := by
    unfold GActual G1Quad; rw [R2Star_eq_R1Quad_on_reg1 a hd0 hd1 hregA hregB]; rfl
  have hIle : GActual a d h w1 I ≤ G1Quad a d h (w1 .A) (w1 .B) (I .A) (I .B) := by
    unfold GActual G1Quad; linarith [R2Star_le_R1Quad a hd0 hd1 I]
  have htay := G1Quad_taylor a d h (w1 .A) (w1 .B) (I .A) (I .B) x0 y0 hd0 hd1
  have hlinA : (Lcoef a d - (w1 .A + h) - 2 * Ccoef d * x0 - Mcoef d * y0) * (I .A - x0) ≤ 0 := by
    linarith [mul_nonpos_of_nonpos_of_nonneg hgA_le (hI .A)]
  have hlinB : (Lcoef a d - (w1 .B + h) - 2 * Ccoef d * y0 - Mcoef d * x0) * (I .B - y0) ≤ 0 := by
    linarith [mul_nonpos_of_nonpos_of_nonneg hgB_le (hI .B)]
  by_cases heq : I .A = x0 ∧ I .B = y0
  · have hIeq : I = pair x0 y0 := funext fun i => by cases i <;> [exact heq.1; exact heq.2]
    rw [hIeq]; exact ⟨le_rfl, fun _ => rfl⟩
  · have hne : I .A - x0 ≠ 0 ∨ I .B - y0 ≠ 0 := by
      by_contra h'; push Not at h'; exact heq ⟨by linarith [h'.1], by linarith [h'.2]⟩
    have hlt : GActual a d h w1 I < GActual a d h w1 (pair x0 y0) := by
      linarith [quad_form_pos hd0 hd1 hne]
    exact ⟨hlt.le, fun h => by linarith⟩

lemma KKT_of_reg1_max {a d h : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {w1 I : Product → ℝ} (hI : Nonneg I)
    (hmax : ∀ J : Product → ℝ, Nonneg J → GActual a d h w1 J ≤ GActual a d h w1 I)
    (hAlt : I .A < Ibar a d (I .B)) (hBlt : I .B < Ibar a d (I .A)) :
    (Lcoef a d - (w1 .A + h) - 2 * Ccoef d * I .A - Mcoef d * I .B ≤ 0) ∧
    (Lcoef a d - (w1 .B + h) - 2 * Ccoef d * I .B - Mcoef d * I .A ≤ 0) ∧
    ((Lcoef a d - (w1 .A + h) - 2 * Ccoef d * I .A - Mcoef d * I .B) * I .A = 0) ∧
    ((Lcoef a d - (w1 .B + h) - 2 * Ccoef d * I .B - Mcoef d * I .A) * I .B = 0) := by
  have hC : 0 < Ccoef d := by
    unfold Ccoef
    have : 0 < 1 - d ^ 2 := by nlinarith
    have : 0 < 12 - d ^ 2 := by nlinarith
    have : 0 < 4 - d ^ 2 := by nlinarith
    positivity
  have h1d : ∀ (g x y : ℝ), 0 ≤ x → x < Ibar a d y → y < Ibar a d x →
      (∀ t : ℝ, 0 ≤ x + t → x + t ≤ Ibar a d y → y ≤ Ibar a d (x + t) → g * t - Ccoef d * t ^ 2 ≤ 0) →
      g ≤ 0 ∧ g * x = 0 := by
    intro g x y hx h1 h2 hloc
    have hle : g ≤ 0 := by
      by_contra hpos; push Not at hpos
      set t := min (min (Ibar a d y - x) (Ibar a d x - y)) (g / (2 * Ccoef d))
      have ht_pos : 0 < t := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
      have ht1 : x + t ≤ Ibar a d y := by
        have : t ≤ Ibar a d y - x := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      have ht2 : y ≤ Ibar a d (x + t) := by
        have ht' : t ≤ Ibar a d x - y := le_trans (min_le_left _ _) (min_le_right _ _)
        unfold Ibar at ht' ⊢; nlinarith
      have hCt : Ccoef d * t ≤ g / 2 := by
        have ht3 : t ≤ g / (2 * Ccoef d) := min_le_right _ _
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Ccoef d)).mp ht3]
      nlinarith [hloc t (by linarith) ht1 ht2]
    refine ⟨hle, ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · ring
    · suffices g = 0 by rw [this, zero_mul]
      by_contra hne
      have hneg : 0 < -g := by have : g < 0 := lt_of_le_of_ne hle hne; linarith
      set t := min (x / 2) ((-g) / (2 * Ccoef d))
      have ht_pos : 0 < t := lt_min (by linarith) (by positivity)
      have ht1 : 0 ≤ x + (-t) := by linarith [min_le_left (x / 2) ((-g) / (2 * Ccoef d))]
      have ht2 : x + (-t) ≤ Ibar a d y := by linarith
      have ht3 : y ≤ Ibar a d (x + (-t)) := by unfold Ibar at h2 ⊢; nlinarith
      have hCt : Ccoef d * t ≤ (-g) / 2 := by
        have ht4 : t ≤ (-g) / (2 * Ccoef d) := min_le_right _ _
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Ccoef d)).mp ht4]
      nlinarith [hloc (-t) ht1 ht2 ht3]
  have hIeq : GActual a d h w1 I = G1Quad a d h (w1 .A) (w1 .B) (I .A) (I .B) := by
    unfold GActual G1Quad; rw [R2Star_eq_R1Quad_on_reg1 a hd0 hd1 hAlt.le hBlt.le]
  have hA := h1d (Lcoef a d - (w1 .A + h) - 2 * Ccoef d * I .A - Mcoef d * I .B) (I .A) (I .B)
    (hI .A) hAlt hBlt (fun t ht0 ht1 ht2 => by
      let J : Product → ℝ := pair (I .A + t) (I .B)
      have hJnn : Nonneg J := fun i => by cases i <;> simp only [J, pair] <;> [exact ht0; exact hI .B]
      have hJeq : GActual a d h w1 J = G1Quad a d h (w1 .A) (w1 .B) (I .A + t) (I .B) := by
        unfold GActual G1Quad; rw [R2Star_eq_R1Quad_on_reg1 a hd0 hd1 ht1 ht2]; rfl
      have htay := G1Quad_taylor a d h (w1 .A) (w1 .B) (I .A + t) (I .B) (I .A) (I .B) hd0 hd1
      linarith [hmax J hJnn, show G1Quad a d h (w1 .A) (w1 .B) (I .A + t) (I .B) -
        G1Quad a d h (w1 .A) (w1 .B) (I .A) (I .B) =
        (Lcoef a d - (w1 .A + h) - 2 * Ccoef d * I .A - Mcoef d * I .B) * t - Ccoef d * t ^ 2 by rw [htay]; ring])
  have hB := h1d (Lcoef a d - (w1 .B + h) - 2 * Ccoef d * I .B - Mcoef d * I .A) (I .B) (I .A)
    (hI .B) hBlt hAlt (fun t ht0 ht1 ht2 => by
      let J : Product → ℝ := pair (I .A) (I .B + t)
      have hJnn : Nonneg J := fun i => by cases i <;> simp only [J, pair] <;> [exact hI .A; exact ht0]
      have hJeq : GActual a d h w1 J = G1Quad a d h (w1 .A) (w1 .B) (I .A) (I .B + t) := by
        unfold GActual G1Quad; rw [R2Star_eq_R1Quad_on_reg1 a hd0 hd1 ht2 ht1]; rfl
      have htay := G1Quad_taylor a d h (w1 .A) (w1 .B) (I .A) (I .B + t) (I .A) (I .B) hd0 hd1
      linarith [hmax J hJnn, show G1Quad a d h (w1 .A) (w1 .B) (I .A) (I .B + t) -
        G1Quad a d h (w1 .A) (w1 .B) (I .A) (I .B) =
        (Lcoef a d - (w1 .B + h) - 2 * Ccoef d * I .B - Mcoef d * I .A) * t - Ccoef d * t ^ 2 by rw [htay]; ring])
  exact ⟨hA.1, hB.1, hA.2, hB.2⟩

/-! ### 4. Period-1 separation and sales uniqueness -/

lemma ssResellerTotal_decomp {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ)}
    {price2 : (Product → ℝ) → ℝ≥0 × ℝ≥0}
    (h2b : Stage2bOptimal a d resp2) (h2a : Stage2aNash resp2 price2)
    (w1 : Product → ℝ) {y : Stock} (hy : y.Feasible) :
    ssResellerTotal a d h resp2 price2 w1 y =
      resellerProfit2 a d (fun _ => 0) w1 y.s1 + GActual a d h w1 y.inv := by
  have h2 := stage2_outcome_eq ha hd0 hd1 h2b h2a (fun i => (hy i).2)
  unfold ssResellerTotal resellerProfit resellerTerm pricesAfter planAfter GActual Plan.q1 Plan.s2
  have hR := h2.2.2; unfold resellerProfit2 at hR ⊢; simp only [add_zero]; linear_combination hR

lemma period1_sales_unique {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    {resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ)}
    {price2 : (Product → ℝ) → ℝ≥0 × ℝ≥0}
    (h2b : Stage2bOptimal a d resp2) (h2a : Stage2aNash resp2 price2)
    {w1 : Product → ℝ} (hw1 : Nonneg w1) {y : Stock}
    (hy : Period1BestResponse a d h resp2 price2 w1 y) :
    y.s1 = q2EC2 a d (fun _ => 0) w1 ∧
    ∀ J : Product → ℝ, Nonneg J → GActual a d h w1 J ≤ GActual a d h w1 y.inv := by
  have h1 := lemma_EC_1 a d ha hd0 hd1 (fun _ => 0) w1 (fun _ => le_rfl) hw1
  have hs1_nn : Nonneg y.s1 := fun i => (hy.1 i).1
  have hI_nn : Nonneg y.inv := fun i => (hy.1 i).2
  let z1 : Stock := ⟨q2EC2 a d (fun _ => 0) w1, y.inv⟩
  have hz1_feas : z1.Feasible := fun i => ⟨h1.1 i, hI_nn i⟩
  have hle1 := hy.2 z1 hz1_feas
  rw [ssResellerTotal_decomp ha hd0 hd1 h2b h2a w1 hz1_feas,
    ssResellerTotal_decomp ha hd0 hd1 h2b h2a w1 hy.1] at hle1
  refine ⟨h1.2.2 _ hs1_nn (le_antisymm (h1.2.1 _ hs1_nn) (by linarith)), fun J hJ => ?_⟩
  let z2 : Stock := ⟨y.s1, J⟩
  have hz2_feas : z2.Feasible := fun i => ⟨hs1_nn i, hJ i⟩
  have hle2 := hy.2 z2 hz2_feas
  rw [ssResellerTotal_decomp ha hd0 hd1 h2b h2a w1 hz2_feas,
    ssResellerTotal_decomp ha hd0 hd1 h2b h2a w1 hy.1] at hle2
  linarith

/-! ### 5. Algebraic identities for SSI outcome and deviation profits -/

lemma invFOC_at_w1SSI (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    invFOC a d h (w1SSI a d h) (w1SSI a d h) = invSSI a d h := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h1m : 1 - d ≠ 0 := by linarith
  have h1p : 1 + d ≠ 0 := by linarith
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h3m : 3 - d ≠ 0 := by linarith
  have h9d2 : 9 - d ^ 2 ≠ 0 := by nlinarith
  unfold invFOC w1SSI invSSI; field_simp; unfold D; ring

lemma invSSI_lt_Ibar {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh0 : 0 ≤ h) :
    invSSI a d h < Ibar a d (invSSI a d h) := by
  have hD := D_pos hd0 hd1
  have h1m : 0 < 1 - d := by linarith
  have h1p : 0 < 1 + d := by linarith
  have h2m : 0 < 2 - d := by linarith
  have h9d2 : 0 < 9 - d ^ 2 := by nlinarith
  have hmb := mb_pos hd0 hd1
  have hdiff : Ibar a d (invSSI a d h) - invSSI a d h =
      (2 + d) * (2 - d) ^ 2 * (2 * a * (1 - d) * (9 - d ^ 2) + h * mb d) /
        (4 * (1 - d) * (1 + d) * D d) := by
    unfold Ibar invSSI mb; field_simp [h1m.ne', h1p.ne', hD.ne']; unfold D; ring
  linarith [show 0 < Ibar a d (invSSI a d h) - invSSI a d h by rw [hdiff]; positivity]

lemma s1EC6_at_w1SSI (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    s1EC6 a d (w1SSI a d h) (w1SSI a d h) = s1SSI a d h := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h1p : 1 + d ≠ 0 := by linarith
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  unfold s1EC6 w1SSI s1SSI; field_simp; unfold D; ring

lemma q1Lin_at_invSSI (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    q1Lin a d (invSSI a d h) (invSSI a d h) = q2SSI a d h := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h1m : 1 - d ≠ 0 := by linarith
  have h1p : 1 + d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  unfold q1Lin Ibar invSSI q2SSI; field_simp; unfold D; ring

lemma PiFOC_eq_PiSSI (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    PiFOC a d h = PiSSI a d h := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h1m : 1 - d ≠ 0 := by linarith
  have h1p : 1 + d ≠ 0 := by linarith
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  unfold PiFOC profitSSI profit2FOC
  rw [s1EC6_at_w1SSI a d h hd0 hd1, invFOC_at_w1SSI a d h hd0 hd1]
  have hw2 : w2FOC a d (invSSI a d h) (invSSI a d h) = w2SSI a d h := by
    unfold w2FOC invSSI w2SSI; field_simp; unfold D; ring
  rw [hw2]
  have hq2 : q2FOC a d (invSSI a d h) (w2SSI a d h) (w2SSI a d h) = q2SSI a d h := by
    unfold q2FOC invSSI w2SSI q2SSI; field_simp; unfold D; ring
  rw [hq2]
  unfold w1SSI s1SSI invSSI w2SSI q2SSI PiSSI Yc; field_simp; ring

lemma profitSSI_le_PiSSI {a d h : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (wA : ℝ) :
    profitSSI a d h wA (w1SSI a d h) ≤ PiSSI a d h := by
  rw [← PiFOC_eq_PiSSI a d h hd0 hd1]; unfold PiFOC
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h3m : 0 < 3 - d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h9d2 : 0 < 9 - d ^ 2 := by nlinarith
  have hD : 0 < D d := D_pos hd0 hd1
  have hnum_pos : 0 < 153 - 27 * d ^ 2 + d ^ 4 := by nlinarith
  have hid : profitSSI a d h (w1SSI a d h) (w1SSI a d h) - profitSSI a d h wA (w1SSI a d h) =
      (153 - 27 * d ^ 2 + d ^ 4) / (2 * (9 - d ^ 2) ^ 2 * (1 - d ^ 2)) *
        (wA - w1SSI a d h) ^ 2 := by
    unfold profitSSI s1EC6 invFOC profit2FOC w2FOC q2FOC w1SSI
    field_simp [h1d2.ne', h3m.ne', h4d2.ne', h9d2.ne', hD.ne']; unfold D; ring
  have hnn : 0 ≤ (153 - 27 * d ^ 2 + d ^ 4) / (2 * (9 - d ^ 2) ^ 2 * (1 - d ^ 2)) *
      (wA - w1SSI a d h) ^ 2 := by positivity
  linarith

lemma PiDev_le_PiSSI {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh : h < hSSI a d) :
    PiDev a d h ≤ PiSSI a d h := by
  rw [← PiFOC_eq_PiSSI a d h hd0 hd1]
  have hthr := ssi_threshold a d ha hd0 hd1
  have hconv := hthr.2.2.2.2.1
  have hroot := hthr.2.2.2.2.2.1
  have hderiv := hthr.2.2.2.2.2.2.2.1
  rcases eq_or_lt_of_le hd0 with rfl | hdpos
  · have hid : PiFOC a 0 h - PiDev a 0 h = (a - 4 * h) ^ 2 / 68 := by
      unfold PiFOC PiDev profitSSI devProfit profit2FOC w2FOC q2FOC s1EC6 invFOC invDevB wDev w1SSI D; ring
    linarith [show 0 ≤ (a - 4 * h) ^ 2 / 68 by positivity]
  · have hd_neg := hderiv hdpos
    set f := fun t => PiFOC a d t - PiDev a d t
    have hdiff : DifferentiableAt ℝ f (hSSI a d) := by
      have hpoly : f = fun t => (f 1 + f (-1) - 2 * f 0) / 2 * t ^ 2 + (f 1 - f (-1)) / 2 * t + f 0 := by
        funext t
        have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
        have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
        have h3m : 3 - d ≠ 0 := by linarith
        have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
        have h9d2 : 9 - d ^ 2 ≠ 0 := by nlinarith
        have h12d2 : 12 - d ^ 2 ≠ 0 := by nlinarith
        have h204 : 204 - 2 * d * (81 - d * (9 + 2 * (4 - d) * d)) ≠ 0 := by
          have : 204 - 2 * d * (81 - d * (9 + 2 * (4 - d) * d)) = 2 * D d := by unfold D; ring
          rw [this]; exact mul_ne_zero two_ne_zero hD
        simp only [f]
        unfold PiFOC PiDev profitSSI devProfit profit2FOC w2FOC q2FOC s1EC6 invFOC invDevB wDev w1SSI
        field_simp; ring
      rw [hpoly]; fun_prop
    have hle := hconv.slope_le_deriv (Set.mem_univ h) (Set.mem_univ (hSSI a d)) hh hdiff
    rw [slope_def_field] at hle
    have hpos_gap : 0 < hSSI a d - h := by linarith
    have hmul := mul_le_mul_of_nonneg_right hle hpos_gap.le
    rw [div_mul_cancel₀ _ hpos_gap.ne'] at hmul
    have hneg_prod : deriv f (hSSI a d) * (hSSI a d - h) < 0 := mul_neg_of_neg_of_pos hd_neg hpos_gap
    linarith [hroot]

lemma singleA_profit_le_PiSSI {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh0 : 0 ≤ h) (hhb : h ≤ hbarSS a d) {wA : ℝ} (hIB0 : invFOC a d h (w1SSI a d h) wA ≤ 0) :
    wA * (s1EC6 a d wA (w1SSI a d h) + invSingle a d h wA) +
      profit2FOC a d (invSingle a d h wA) 0 ≤ PiSSI a d h := by
  have hD := D_pos hd0 hd1
  have hmb := mb_pos hd0 hd1
  have h1m : 0 < 1 - d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2m : 0 < 2 - d := by linarith
  have h3m : 0 < 3 - d := by linarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h8d2 : 0 < 8 - d ^ 2 := by nlinarith
  have h9d2 : 0 < 9 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  rcases eq_or_lt_of_le hd0 with rfl | hdpos
  · have hinv0 : invFOC a 0 h (w1SSI a 0 h) wA = invSSI a 0 h := by unfold invFOC invSSI w1SSI D; ring
    have hhb0 : hbarSS a 0 = a / 4 := by unfold hbarSS; ring
    have hh_eq : h = a / 4 := by
      have : invSSI a 0 h = (5 * a - 20 * h) / 34 := by unfold invSSI D; ring
      linarith
    rw [hh_eq]
    have hid : PiSSI a 0 (a / 4) -
        (wA * (s1EC6 a 0 wA (w1SSI a 0 (a / 4)) + invSingle a 0 (a / 4) wA) +
          profit2FOC a 0 (invSingle a 0 (a / 4) wA) 0) =
        17 / 18 * (a / 2 - wA) ^ 2 := by
      unfold PiSSI Yc s1EC6 invSingle profit2FOC w2FOC q2FOC w1SSI D; ring
    linarith [show 0 ≤ 17 / 18 * (a / 2 - wA) ^ 2 by positivity]
  · set wA0 := ((12 - d ^ 2) * w1SSI a d h - (3 + d) * (a * (3 - d) * (1 - d) - (2 - d) ^ 2 * h)) /
      (d * (8 - d ^ 2))
    have hwA_le : wA ≤ wA0 := by
      have hid : invFOC a d h (w1SSI a d h) wA =
          (d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2))) * (wA - wA0) := by
        simp only [wA0]; unfold invFOC; field_simp [hdpos.ne', h8d2.ne', h3m.ne', h9d2.ne', h1d2.ne']; ring
      rw [hid] at hIB0
      have hpos : 0 < d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) := by positivity
      nlinarith
    have hinv_eq : invFOC a d h wA0 (w1SSI a d h) = invSingle a d h wA0 := by
      simp only [wA0]; unfold invFOC invSingle
      field_simp [hdpos.ne', h8d2.ne', h3m.ne', h9d2.ne', h12d2.ne', h1d2.ne']; ring
    have hinvB_zero : invFOC a d h (w1SSI a d h) wA0 = 0 := by
      simp only [wA0]; unfold invFOC; field_simp [hdpos.ne', h8d2.ne', h3m.ne', h9d2.ne', h1d2.ne']; ring
    let PA := fun w => w * (s1EC6 a d w (w1SSI a d h) + invSingle a d h w) +
      profit2FOC a d (invSingle a d h w) 0
    have hPA_at_wA0 : PA wA0 = profitSSI a d h wA0 (w1SSI a d h) := by
      simp only [PA]; unfold profitSSI; rw [hinv_eq, hinvB_zero]
    set dPA0 := ((12 - d ^ 2) ^ 2 * (a * (1 - d) - 2 * wA0 + d * w1SSI a d h)
      + (4 - d ^ 2) * (2 + d) ^ 2 * (a * (3 - d) * (1 - d) - (2 - d) ^ 2 * (h + wA0))
      - (12 - d ^ 2) * (4 - d ^ 2) ^ 2 * wA0
      + 4 * a * (2 + d) * (1 - d) * (12 - d ^ 2)) / (2 * (12 - d ^ 2) ^ 2 * (1 - d ^ 2))
    have htay : PA wA0 - PA wA = dPA0 * (wA0 - wA) +
        ((12 - d ^ 2) ^ 2 + (4 - d ^ 2) ^ 2 * (8 - d ^ 2)) /
          (2 * (12 - d ^ 2) ^ 2 * (1 - d ^ 2)) * (wA0 - wA) ^ 2 := by
      simp only [PA, dPA0]; unfold s1EC6 invSingle profit2FOC w2FOC q2FOC
      field_simp [h12d2.ne', h1d2.ne', h4d2.ne']; ring
    have hdPA0_nn : 0 ≤ dPA0 := by
      let numF : ℝ → ℝ := fun t =>
        let wB := w1SSI a d t
        let dw0 := (12 - d ^ 2) * wB - (3 + d) * (a * (3 - d) * (1 - d) - (2 - d) ^ 2 * t)
        d * (8 - d ^ 2) * ((12 - d ^ 2) ^ 2 * (a * (1 - d) + d * wB) +
          (4 - d ^ 2) * (2 + d) ^ 2 * (a * (3 - d) * (1 - d) - (2 - d) ^ 2 * t) +
          4 * a * (2 + d) * (1 - d) * (12 - d ^ 2)) -
        (2 * (12 - d ^ 2) ^ 2 + (4 - d ^ 2) * (2 + d) ^ 2 * (2 - d) ^ 2 +
          (12 - d ^ 2) * (4 - d ^ 2) ^ 2) * dw0
      have hnum_eq : dPA0 = numF h / (2 * d * (8 - d ^ 2) * (12 - d ^ 2) ^ 2 * (1 - d ^ 2)) := by
        simp only [dPA0, numF, wA0]; field_simp [hdpos.ne', h8d2.ne', h12d2.ne', h1d2.ne']; ring
      rw [hnum_eq]; apply div_nonneg _ (by positivity)
      have hlin := linear_in_interval (f := numF) (c0 := numF 0) (c1 := numF 1 - numF 0)
        (fun t => by simp only [numF]; unfold w1SSI; field_simp [hD.ne']; ring) hh0 hhb (hbarSS_pos ha hd0 hd1)
      have h0 : 0 ≤ numF 0 := by
        have hB : D d * numF 0 = a * (1 - d) *
            (146880 * (1 - d) ^ 12 + 1718496 * d * (1 - d) ^ 11 + 9151200 * d ^ 2 * (1 - d) ^ 10 +
              29355024 * d ^ 3 * (1 - d) ^ 9 + 63239196 * d ^ 4 * (1 - d) ^ 8 +
              96484382 * d ^ 5 * (1 - d) ^ 7 + 106994696 * d ^ 6 * (1 - d) ^ 6 +
              86947222 * d ^ 7 * (1 - d) ^ 5 + 51403634 * d ^ 8 * (1 - d) ^ 4 +
              21561369 * d ^ 9 * (1 - d) ^ 3 + 6088748 * d ^ 10 * (1 - d) ^ 2 +
              1038779 * d ^ 11 * (1 - d) + 80916 * d ^ 12) := by
          simp only [numF]; rw [w1SSI_at_zero]; field_simp [hD.ne']; unfold D; ring
        have hnn : 0 ≤ D d * numF 0 := by rw [hB]; positivity
        exact nonneg_of_mul_nonneg_right hnn hD
      have hhb_nn : 0 ≤ numF (hbarSS a d) := by
        have hB : mb d * numF (hbarSS a d) =
            a * (1 - d) * d ^ 3 * (8 - d ^ 2) * (12 - d ^ 2) *
              (80 * (1 - d) ^ 4 + 336 * d * (1 - d) ^ 3 + 510 * d ^ 2 * (1 - d) ^ 2 +
                330 * d ^ 3 * (1 - d) + 77 * d ^ 4) := by
          simp only [numF]; rw [w1SSI_at_hbarSS a d hd0 hd1]; unfold hbarSS
          rw [show (30 - d * (9 + d * (3 - d))) = mb d from rfl]
          field_simp [h2m.ne', hmb.ne']; unfold mb; ring
        have hnn : 0 ≤ mb d * numF (hbarSS a d) := by rw [hB]; positivity
        exact nonneg_of_mul_nonneg_right hnn hmb
      exact le_trans (le_min h0 hhb_nn) hlin.1
    have h1 : 0 ≤ dPA0 * (wA0 - wA) := mul_nonneg hdPA0_nn (by linarith)
    have h2 : 0 ≤ ((12 - d ^ 2) ^ 2 + (4 - d ^ 2) ^ 2 * (8 - d ^ 2)) /
        (2 * (12 - d ^ 2) ^ 2 * (1 - d ^ 2)) * (wA0 - wA) ^ 2 := by positivity
    linarith [profitSSI_le_PiSSI (a := a) (h := h) hd0 hd1 wA0]

lemma invDevB_pos_and_lt_Ibar {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh0 : 0 ≤ h) (hhb : h < hbarSS a d) :
    0 < invDevB a d h ∧ invDevB a d h < Ibar a d 0 := by
  have hD := D_pos hd0 hd1
  have hmb := mb_pos hd0 hd1
  have h1m : 0 < 1 - d := by linarith
  have h1p : 0 < 1 + d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h2m : 0 < 2 - d := by linarith
  have h3m : 0 < 3 - d := by linarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have hhb_pos := hbarSS_pos ha hd0 hd1
  have hlin := linear_in_interval (f := invDevB a d) (c0 := invDevB a d 0) (c1 := invDevB a d 1 - invDevB a d 0)
    (fun t => by unfold invDevB w1SSI; field_simp [h12d2.ne', h1d2.ne', hD.ne']; ring) hh0 hhb.le hhb_pos
  have hhb_zero : invDevB a d (hbarSS a d) = 0 := by
    unfold invDevB; rw [w1SSI_at_hbarSS a d hd0 hd1]; unfold hbarSS
    rw [show (30 - d * (9 + d * (3 - d))) = mb d from rfl]
    field_simp [h2m.ne', hmb.ne', h12d2.ne', h1d2.ne']; unfold mb; ring
  have h0_pos : 0 < invDevB a d 0 := by
    unfold invDevB; rw [w1SSI_at_zero]
    have hnum : a * (3 - d) * (1 - d) - (2 - d) ^ 2 * (0 + 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) / D d) =
        a * (1 - d) * (3 - d) * (30 * (1 - d) ^ 2 + 51 * d * (1 - d) + 20 * d ^ 2) / D d := by
      field_simp [hD.ne']; unfold D; ring
    rw [hnum]; positivity
  have h0_lt : invDevB a d 0 < Ibar a d 0 := by
    unfold invDevB Ibar; rw [w1SSI_at_zero]
    have hdiff : (a * (2 + d) / (1 + d) - 2 * d * 0) / 4 -
        (2 + d) ^ 2 * (a * (3 - d) * (1 - d) - (2 - d) ^ 2 * (0 + 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) / D d)) /
          (2 * (12 - d ^ 2) * (1 - d ^ 2)) =
        a * (2 + d) * (864 * (1 - d) ^ 6 + 4260 * d * (1 - d) ^ 5 + 8436 * d ^ 2 * (1 - d) ^ 4 +
          8585 * d ^ 3 * (1 - d) ^ 3 + 4744 * d ^ 4 * (1 - d) ^ 2 + 1353 * d ^ 5 * (1 - d) +
          156 * d ^ 6) / (4 * (1 + d) * (12 - d ^ 2) * D d) := by
      field_simp [h1p.ne', h1d2.ne', h12d2.ne', hD.ne']; unfold D; ring
    linarith [show 0 < (a * (2 + d) / (1 + d) - 2 * d * 0) / 4 -
      (2 + d) ^ 2 * (a * (3 - d) * (1 - d) - (2 - d) ^ 2 * (0 + 2 * a * (3 - d) ^ 2 * (3 + d) * (1 - d) / D d)) /
        (2 * (12 - d ^ 2) * (1 - d ^ 2)) by rw [hdiff]; positivity]
  constructor
  · have haff : ∀ t, invDevB a d t = invDevB a d 0 + (invDevB a d 1 - invDevB a d 0) * t := fun t => by
      unfold invDevB w1SSI; field_simp [h12d2.ne', h1d2.ne', hD.ne']; ring
    have hslope : invDevB a d 1 - invDevB a d 0 = -invDevB a d 0 / hbarSS a d := by
      have h2 := haff (hbarSS a d); rw [hhb_zero] at h2; field_simp [hhb_pos.ne']; linarith
    have heq : invDevB a d h = (hbarSS a d - h) / hbarSS a d * invDevB a d 0 := by
      rw [haff h, hslope]; field_simp [hhb_pos.ne']; ring
    rw [heq]
    have : 0 < hbarSS a d - h := by linarith
    positivity
  · have h2p : 0 < 2 + d := by linarith
    exact lt_of_le_of_lt hlin.2 (max_lt h0_lt (by rw [hhb_zero]; unfold Ibar; simp only [mul_zero, sub_zero]; positivity))

/-! ### 6. Unilateral deviation analysis -/

lemma KKT_point_in_reg1 {a d h wA wB x0 y0 : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hx0 : 0 ≤ x0) (hy0 : 0 ≤ y0)
    (hwA : a * d * (1 - d) / (2 * (4 - d ^ 2)) < wA + h)
    (hwB : a * d * (1 - d) / (2 * (4 - d ^ 2)) < wB + h)
    (hcsA : (Lcoef a d - (wA + h) - 2 * Ccoef d * x0 - Mcoef d * y0) * x0 = 0)
    (hcsB : (Lcoef a d - (wB + h) - 2 * Ccoef d * y0 - Mcoef d * x0) * y0 = 0) :
    x0 < Ibar a d y0 ∧ y0 < Ibar a d x0 := by
  have hC : 0 < Ccoef d := by
    unfold Ccoef
    have : 0 < 1 - d ^ 2 := by nlinarith
    have : 0 < 12 - d ^ 2 := by nlinarith
    have : 0 < 4 - d ^ 2 := by nlinarith
    positivity
  have h1p : 0 < 1 + d := by linarith
  have hhalf : ∀ {u v w1 w2 : ℝ}, 0 ≤ u → 0 ≤ v →
      a * d * (1 - d) / (2 * (4 - d ^ 2)) < w1 + h →
      a * d * (1 - d) / (2 * (4 - d ^ 2)) < w2 + h →
      (Lcoef a d - (w1 + h) - 2 * Ccoef d * u - Mcoef d * v) * u = 0 →
      (Lcoef a d - (w2 + h) - 2 * Ccoef d * v - Mcoef d * u) * v = 0 →
      u < Ibar a d v := by
    intro u v w1 w2 hu hv hw1 hw2 hc1 hc2
    by_contra hge; push Not at hge
    have hg1 : Lcoef a d - (w1 + h) - 2 * Ccoef d * u - Mcoef d * v < 0 := by
      have h1 := grad_R1Quad_at_Ibar_le (a := a) hd0 hd1 hv
      have h2 : 2 * Ccoef d * Ibar a d v ≤ 2 * Ccoef d * u := mul_le_mul_of_nonneg_left hge (by positivity)
      linarith
    have hu0 : u = 0 := by
      rcases mul_eq_zero.mp hc1 with h | h
      · linarith
      · exact h
    rw [hu0] at hge
    have hv_ge : Ibar a d u ≤ v := by
      rw [hu0]; unfold Ibar at hge ⊢
      have hpos : 0 < a * (2 + d) / (1 + d) := by positivity
      have : a * (2 + d) / (1 + d) ≤ 2 * d * v := by linarith
      have : 2 * d * v ≤ 4 * v := by nlinarith
      linarith
    have hg2 : Lcoef a d - (w2 + h) - 2 * Ccoef d * v - Mcoef d * u < 0 := by
      have h1 := grad_R1Quad_at_Ibar_le (a := a) hd0 hd1 hu
      have h2 : 2 * Ccoef d * Ibar a d u ≤ 2 * Ccoef d * v := mul_le_mul_of_nonneg_left hv_ge (by positivity)
      linarith
    have hv0 : v = 0 := by
      rcases mul_eq_zero.mp hc2 with h | h
      · linarith
      · exact h
    rw [hv0] at hge; unfold Ibar at hge
    linarith [show 0 < a * (2 + d) / (1 + d) by positivity]
  exact ⟨hhalf hx0 hy0 hwA hwB hcsA hcsB, hhalf hy0 hx0 hwB hwA hcsB hcsA⟩

lemma unilateral_dev_out_reg1 {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh0 : 0 ≤ h) (hhb : h < hbarSS a d) {wA : ℝ} (hwA : 0 ≤ wA)
    {I : Product → ℝ} (hI : Nonneg I)
    (hmax : ∀ J : Product → ℝ, Nonneg J →
      GActual a d h (pair wA (w1SSI a d h)) J ≤ GActual a d h (pair wA (w1SSI a d h)) I)
    (hA_out : Ibar a d (I .B) ≤ I .A) :
    wA * (q2EC2 a d (fun _ => 0) (pair wA (w1SSI a d h)) .A + I .A) + pi2Star a d I .A ≤ PiSSI a d h := by
  have hthr := ssi_threshold a d ha hd0 hd1
  have hwB_bds := w1SSI_pos_and_lt ha hd0 hd1 hh0 hhb.le
  have hwB_gt := w1SSI_add_h_gt_bound ha hd0 hd1 hh0 hhb.le
  have hdev := invDevB_pos_and_lt_Ibar ha hd0 hd1 hh0 hhb
  have h1m : 0 < 1 - d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h9d2 : 0 < 9 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  set w1 := pair wA (w1SSI a d h)
  have hw1_nn : Nonneg w1 := fun i => by cases i <;> simp only [w1, pair] <;> [exact hwA; exact hwB_bds.1.le]
  have hqA0 : q2Star a d I .A = 0 := by
    have hA := eval_wEC4_q2Star a hd0 hd1 I .A
    have hB := eval_wEC4_q2Star a hd0 hd1 I .B
    simp only [Product.other] at hA hB
    by_cases hBl : I .B < Ibar a d (I .A)
    · by_cases hH : I .A < Ihat a d (I .B)
      · exact (hB.2.1 ⟨hBl, hA_out, hH⟩).2.2.2.2
      · push Not at hH
        by_cases hT : 2 * d * I .A < a - 2 * I .B
        · exact (hB.2.2.1 ⟨hBl, hH, hT⟩).2.2.2.2
        · exact (hB.2.2.2.2 ⟨hBl, hH, not_lt.mp hT⟩).2.2.2
    · exact (hA.2.2.2.1 ⟨hA_out, not_lt.mp hBl⟩).2
  have hwA_small : wA ≤ a * d * (1 - d) / (2 * (4 - d ^ 2)) := by
    by_contra hbig; push Not at hbig
    have hwA_gt : a * d * (1 - d) / (2 * (4 - d ^ 2)) < wA + h := by linarith
    have hex : ∃ x0 y0 : ℝ, 0 ≤ x0 ∧ 0 ≤ y0 ∧
        Lcoef a d - (w1 .A + h) - 2 * Ccoef d * x0 - Mcoef d * y0 ≤ 0 ∧
        Lcoef a d - (w1 .B + h) - 2 * Ccoef d * y0 - Mcoef d * x0 ≤ 0 ∧
        (Lcoef a d - (w1 .A + h) - 2 * Ccoef d * x0 - Mcoef d * y0) * x0 = 0 ∧
        (Lcoef a d - (w1 .B + h) - 2 * Ccoef d * y0 - Mcoef d * x0) * y0 = 0 := by
      by_cases hc1 : 0 ≤ invFOC a d h wA (w1SSI a d h) ∧ 0 ≤ invFOC a d h (w1SSI a d h) wA
      · refine ⟨invFOC a d h wA (w1SSI a d h), invFOC a d h (w1SSI a d h) wA, hc1.1, hc1.2, ?_, ?_, ?_, ?_⟩
        · simp only [w1, pair]; rw [grad_at_invFOC a d h wA (w1SSI a d h) hd0 hd1]
        · simp only [w1, pair]; rw [grad_at_invFOC a d h (w1SSI a d h) wA hd0 hd1]
        · simp only [w1, pair]; rw [grad_at_invFOC a d h wA (w1SSI a d h) hd0 hd1, zero_mul]
        · simp only [w1, pair]; rw [grad_at_invFOC a d h (w1SSI a d h) wA hd0 hd1, zero_mul]
      · by_cases hc2 : invFOC a d h wA (w1SSI a d h) ≤ 0
        · refine ⟨0, invSingle a d h (w1SSI a d h), le_rfl, hdev.1.le, ?_, ?_, by ring, ?_⟩
          · simp only [w1, pair, mul_zero, sub_zero]
            rw [grad_B_at_invSingle a d h (w1SSI a d h) wA hd0 hd1]
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hc2
          · simp only [w1, pair, mul_zero, sub_zero]; rw [grad_at_invSingle a d h (w1SSI a d h) hd0 hd1]
          · simp only [w1, pair, mul_zero, sub_zero]; rw [grad_at_invSingle a d h (w1SSI a d h) hd0 hd1, zero_mul]
        · push Not at hc2
          have hBneg : invFOC a d h (w1SSI a d h) wA ≤ 0 := by
            by_contra hp; push Not at hp; exact hc1 ⟨hc2.le, hp.le⟩
          have hwA_lt_wB : wA ≤ w1SSI a d h := by
            have hinv_pos : 0 < invFOC a d h (w1SSI a d h) (w1SSI a d h) := (hthr.1 h).mpr hhb
            have hdiff : invFOC a d h (w1SSI a d h) (w1SSI a d h) - invFOC a d h (w1SSI a d h) wA =
                (d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2))) * (w1SSI a d h - wA) := by
              unfold invFOC; ring
            have hc_nn : 0 ≤ d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) := by
              have : 0 < 8 - d ^ 2 := by nlinarith
              positivity
            nlinarith
          have hsing_nn : 0 ≤ invSingle a d h wA := by
            have hge : invDevB a d h ≤ invSingle a d h wA := by
              unfold invDevB invSingle
              have h1 : (2 - d) ^ 2 * (h + wA) ≤ (2 - d) ^ 2 * (h + w1SSI a d h) :=
                mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) (by positivity)
            linarith [hdev.1]
          refine ⟨invSingle a d h wA, 0, hsing_nn, le_rfl, ?_, ?_, ?_, by ring⟩
          · simp only [w1, pair, mul_zero, sub_zero]; rw [grad_at_invSingle a d h wA hd0 hd1]
          · simp only [w1, pair, mul_zero, sub_zero]
            rw [grad_B_at_invSingle a d h wA (w1SSI a d h) hd0 hd1]
            exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hBneg
          · simp only [w1, pair, mul_zero, sub_zero]; rw [grad_at_invSingle a d h wA hd0 hd1, zero_mul]
    rcases hex with ⟨x0, y0, hx0, hy0, hgA, hgB, hcsA, hcsB⟩
    have hreg := KKT_point_in_reg1 ha hd0 hd1 hx0 hy0 hwA_gt hwB_gt hcsA hcsB
    have huniq := unique_GActual_max_of_KKT (h := h) (w1 := w1) hd0 hd1 hreg.1.le hreg.2.le hgA hgB hcsA hcsB
    have hIeq := (huniq I hI).2 (le_antisymm (huniq I hI).1 (hmax (pair x0 y0)
      (fun i => by cases i <;> [exact hx0; exact hy0])))
    rw [hIeq] at hA_out; simp only [pair] at hA_out; linarith [hreg.1]
  have hs1_le_half : q2EC2 a d (fun _ => 0) w1 .A ≤ a / 2 := by
    unfold q2EC2 wbar2 what2; simp only [w1, pair, Product.other, mul_zero, sub_zero, add_zero]
    split_ifs
    · have : a * (1 - d) - wA + d * w1SSI a d h ≤ a * (1 - d ^ 2) := by nlinarith [hwB_bds.2]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    · linarith
    · linarith
  have hIA_le := (max_inv_le ha hd0 hd1 hh0 hw1_nn hI hmax).1
  have hs1_nn := (lemma_EC_1 a d ha hd0 hd1 (fun _ => 0) w1 (fun _ => le_rfl) hw1_nn).1 .A
  unfold pi2Star; rw [hqA0, mul_zero, add_zero]
  have hprod : wA * (q2EC2 a d (fun _ => 0) w1 .A + I .A) ≤
      a * d * (1 - d) / (2 * (4 - d ^ 2)) * (7 * a / 4) :=
    mul_le_mul hwA_small (by linarith) (by linarith [hI .A]) (by positivity)
  have hrew : a * d * (1 - d) / (2 * (4 - d ^ 2)) * (7 * a / 4) = 7 * a ^ 2 * d * (1 - d) / (8 * (4 - d ^ 2)) := by
    field_simp [h4d2.ne']; ring
  linarith [PiSSI_gt_low_bound (h := h) ha hd0 hd1]

lemma unilateral_dev_reg1_IA_pos {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh0 : 0 ≤ h) (hhb : h < hbarSS a d) {wA : ℝ} (_hwA : 0 ≤ wA)
    {I : Product → ℝ} (hI : Nonneg I)
    (hKKT : (Lcoef a d - (pair wA (w1SSI a d h) .A + h) - 2 * Ccoef d * I .A - Mcoef d * I .B ≤ 0) ∧
      (Lcoef a d - (pair wA (w1SSI a d h) .B + h) - 2 * Ccoef d * I .B - Mcoef d * I .A ≤ 0) ∧
      ((Lcoef a d - (pair wA (w1SSI a d h) .A + h) - 2 * Ccoef d * I .A - Mcoef d * I .B) * I .A = 0) ∧
      ((Lcoef a d - (pair wA (w1SSI a d h) .B + h) - 2 * Ccoef d * I .B - Mcoef d * I .A) * I .B = 0))
    (hIApos : 0 < I .A)
    (hs1_of_wb : wA ≤ wbbar1 a d (w1SSI a d h) → q2EC2 a d (fun _ => 0) (pair wA (w1SSI a d h)) .A = s1EC6 a d wA (w1SSI a d h)) :
    wA * (q2EC2 a d (fun _ => 0) (pair wA (w1SSI a d h)) .A + I .A) + profit2FOC a d (I .A) (I .B) ≤ PiSSI a d h := by
  have hthr := ssi_threshold a d ha hd0 hd1
  have hwB_bds := w1SSI_pos_and_lt ha hd0 hd1 hh0 hhb.le
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
  have h9d2 : 0 < 9 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  have hC : 0 < Ccoef d := by unfold Ccoef; positivity
  rcases eq_or_lt_of_le (hI .B) with hIB0 | hIBpos
  · have hgradA0 : Lcoef a d - (wA + h) - 2 * Ccoef d * I .A - Mcoef d * I .B = 0 :=
      (mul_eq_zero.mp hKKT.2.2.1).resolve_right hIApos.ne'
    have hIA_eq : I .A = invSingle a d h wA := by
      have h1 := grad_at_invSingle a d h wA hd0 hd1
      rw [← hIB0] at hgradA0
      have hmul : 2 * Ccoef d * (I .A - invSingle a d h wA) = 0 := by linarith
      have hsub : I .A - invSingle a d h wA = 0 := (mul_eq_zero.mp hmul).resolve_left (by positivity)
      linarith
    have hIB_neg : invFOC a d h (w1SSI a d h) wA ≤ 0 := by
      have h1 := grad_B_at_invSingle a d h wA (w1SSI a d h) hd0 hd1
      have h2 := hKKT.2.1; rw [← hIB0, hIA_eq] at h2; simp only [pair] at h2
      exact nonpos_of_mul_nonpos_right (by linarith) (by positivity : (0 : ℝ) < 2 * (9 - d ^ 2) * (1 - d ^ 2) / (12 - d ^ 2))
    have hwbA : wA ≤ wbbar1 a d (w1SSI a d h) := by
      have hinv_pos : 0 < invFOC a d h (w1SSI a d h) (w1SSI a d h) := (hthr.1 h).mpr hhb
      have hdiff : invFOC a d h (w1SSI a d h) (w1SSI a d h) - invFOC a d h (w1SSI a d h) wA =
          (d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2))) * (w1SSI a d h - wA) := by
        unfold invFOC; ring
      have h8d : 0 < 8 - d ^ 2 := by nlinarith
      have hc_nn : 0 ≤ d * (8 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2)) :=
        div_nonneg (mul_nonneg hd0 h8d.le) (by positivity)
      have hwA_le_wB : wA ≤ w1SSI a d h := by
        by_contra hgt; push Not at hgt
        have hnp := mul_nonpos_of_nonneg_of_nonpos hc_nn (show w1SSI a d h - wA ≤ 0 by linarith)
        linarith
      unfold wbbar1; linarith [hwB_bds.2, mul_nonneg hd0 hwB_bds.1.le]
    rw [hs1_of_wb hwbA, hIA_eq, ← hIB0]
    exact singleA_profit_le_PiSSI ha hd0 hd1 hh0 hhb.le hIB_neg
  · have hgradA0 : Lcoef a d - (wA + h) - 2 * Ccoef d * I .A - Mcoef d * I .B = 0 :=
      (mul_eq_zero.mp hKKT.2.2.1).resolve_right hIApos.ne'
    have hgradB0 : Lcoef a d - (w1SSI a d h + h) - 2 * Ccoef d * I .B - Mcoef d * I .A = 0 :=
      (mul_eq_zero.mp hKKT.2.2.2).resolve_right hIBpos.ne'
    set u := I .A - invFOC a d h wA (w1SSI a d h)
    set v := I .B - invFOC a d h (w1SSI a d h) wA
    have heq1 : 2 * Ccoef d * u + Mcoef d * v = 0 := by
      simp only [u, v]; linarith [grad_at_invFOC a d h wA (w1SSI a d h) hd0 hd1]
    have heq2 : 2 * Ccoef d * v + Mcoef d * u = 0 := by
      simp only [u, v]; linarith [grad_at_invFOC a d h (w1SSI a d h) wA hd0 hd1]
    have hquad0 : Ccoef d * (u ^ 2 + v ^ 2) + Mcoef d * u * v = 0 := by
      have : 2 * (Ccoef d * (u ^ 2 + v ^ 2) + Mcoef d * u * v) =
          u * (2 * Ccoef d * u + Mcoef d * v) + v * (2 * Ccoef d * v + Mcoef d * u) := by ring
      rw [heq1, heq2] at this; linarith
    have huv : u = 0 ∧ v = 0 := by
      by_contra hne
      have hne' : u ≠ 0 ∨ v ≠ 0 := by by_contra h'; push Not at h'; exact hne h'
      linarith [quad_form_pos hd0 hd1 hne']
    have hIA_eq : I .A = invFOC a d h wA (w1SSI a d h) := by simp only [u] at huv; linarith [huv.1]
    have hIB_eq : I .B = invFOC a d h (w1SSI a d h) wA := by simp only [v] at huv; linarith [huv.2]
    have hwbA : wA ≤ wbbar1 a d (w1SSI a d h) := by
      have hwbar : wA < wbarSS1 a d h (w1SSI a d h) := by
        rw [hIA_eq] at hIApos
        have hid : invFOC a d h wA (w1SSI a d h) =
            ((12 - d ^ 2) / (2 * (9 - d ^ 2) * (1 - d ^ 2))) * (wbarSS1 a d h (w1SSI a d h) - wA) := by
          unfold invFOC wbarSS1; field_simp [h12d2.ne', (show 3 - d ≠ 0 by linarith), h9d2.ne', h1d2.ne']; ring
        rw [hid] at hIApos
        have : 0 < wbarSS1 a d h (w1SSI a d h) - wA := pos_of_mul_pos_right hIApos (by positivity)
        linarith
      have hle_bbar : wbarSS1 a d h (w1SSI a d h) ≤ wbbar1 a d (w1SSI a d h) := by
        unfold wbarSS1 wbbar1; rw [div_le_iff₀ h12d2]
        have hid : (a * (1 - d) + d * w1SSI a d h) * (12 - d ^ 2) -
            ((3 + d) * (a * (3 - d) * (1 - d) - (2 - d) ^ 2 * h) + d * (8 - d ^ 2) * w1SSI a d h) =
            3 * a * (1 - d) + (3 + d) * (2 - d) ^ 2 * h + 4 * d * w1SSI a d h := by ring
        have : 0 < 1 - d := by linarith
        have : 0 < 3 + d := by linarith
        have : 0 ≤ 3 * a * (1 - d) + (3 + d) * (2 - d) ^ 2 * h + 4 * d * w1SSI a d h := by
          have := hwB_bds.1; positivity
        linarith
      linarith
    rw [hs1_of_wb hwbA, hIA_eq, hIB_eq]
    exact profitSSI_le_PiSSI hd0 hd1 wA

lemma unilateral_dev_le_PiSSI {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh0 : 0 ≤ h) (hh : h < hSSI a d) {wA : ℝ} (hwA : 0 ≤ wA)
    {I : Product → ℝ} (hI : Nonneg I)
    (hmax : ∀ J : Product → ℝ, Nonneg J →
      GActual a d h (pair wA (w1SSI a d h)) J ≤ GActual a d h (pair wA (w1SSI a d h)) I) :
    wA * (q2EC2 a d (fun _ => 0) (pair wA (w1SSI a d h)) .A + I .A) + pi2Star a d I .A ≤ PiSSI a d h := by
  have hthr := ssi_threshold a d ha hd0 hd1
  have hhb : h < hbarSS a d := lt_of_lt_of_le hh hthr.2.2.2.2.2.2.2.2.2.2.1
  by_cases hA_out : Ibar a d (I .B) ≤ I .A
  · exact unilateral_dev_out_reg1 ha hd0 hd1 hh0 hhb hwA hI hmax hA_out
  · push Not at hA_out
    have hwB_bds := w1SSI_pos_and_lt ha hd0 hd1 hh0 hhb.le
    have hwB_gt := w1SSI_add_h_gt_bound ha hd0 hd1 hh0 hhb.le
    have hB_in : I .B < Ibar a d (I .A) := no_max_with_IB_ge_Ibar ha hd0 hd1 hI hwB_gt hmax hA_out
    have hKKT := KKT_of_reg1_max hd0 hd1 hI hmax hA_out hB_in
    have h1p : 0 < 1 + d := by linarith
    have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
    have h4d2 : 0 < 4 - d ^ 2 := by nlinarith
    have h9d2 : 0 < 9 - d ^ 2 := by nlinarith
    have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
    have hC : 0 < Ccoef d := by unfold Ccoef; positivity
    set w1 := pair wA (w1SSI a d h)
    have hpi2_eq : pi2Star a d I .A = profit2FOC a d (I .A) (I .B) := by
      have hsp := (eval_wEC4_q2Star a hd0 hd1 I .A).1 ⟨hA_out, hB_in⟩
      simp only [Product.other] at hsp
      unfold pi2Star profit2FOC w2FOC q2FOC; rw [hsp.1, hsp.2]; unfold q1Lin Ibar
      field_simp [h1p.ne', h1d2.ne', h4d2.ne']; ring
    rw [hpi2_eq]
    have hs1_of_wb : wA ≤ wbbar1 a d (w1SSI a d h) → q2EC2 a d (fun _ => 0) w1 .A = s1EC6 a d wA (w1SSI a d h) := by
      intro hwb
      have hwbB : w1SSI a d h ≤ a * (1 - d) + d * wA := by linarith [hwB_bds.2, mul_nonneg hd0 hwA]
      unfold q2EC2 wbar2 s1EC6; simp only [w1, pair, Product.other, mul_zero, sub_zero]
      unfold wbbar1 at hwb; rw [if_pos ⟨hwb, hwbB⟩]
    rcases eq_or_lt_of_le (hI .A) with hIA0 | hIApos
    · rcases eq_or_lt_of_le (hI .B) with hIB0 | hIBpos
      · exfalso
        have hdev := (invDevB_pos_and_lt_Ibar ha hd0 hd1 hh0 hhb).1
        have hgradB := hKKT.2.1; rw [← hIA0, ← hIB0] at hgradB
        have h1 := grad_at_invSingle a d h (w1SSI a d h) hd0 hd1
        have hrel : Lcoef a d - (w1 .B + h) - 2 * Ccoef d * 0 - Mcoef d * 0 = 2 * Ccoef d * invDevB a d h := by
          simp only [w1, pair]; unfold invDevB; unfold invSingle at h1; linarith
        linarith [mul_pos (by positivity : (0 : ℝ) < 2 * Ccoef d) hdev]
      · have hgradB0 : Lcoef a d - (w1 .B + h) - 2 * Ccoef d * I .B - Mcoef d * I .A = 0 :=
          (mul_eq_zero.mp hKKT.2.2.2).resolve_right hIBpos.ne'
        have hIB_eq : I .B = invDevB a d h := by
          have h1 := grad_at_invSingle a d h (w1SSI a d h) hd0 hd1
          rw [← hIA0] at hgradB0; simp only [w1, pair] at hgradB0
          unfold invDevB; unfold invSingle at h1; nlinarith
        rw [← hIA0, hIB_eq, add_zero]
        have hPiDev_le := PiDev_le_PiSSI ha hd0 hd1 hh
        by_cases hwb : wA ≤ wbbar1 a d (w1SSI a d h)
        · rw [hs1_of_wb hwb]; exact le_trans (hthr.2.2.2.1 h wA) hPiDev_le
        · push Not at hwb
          have hs1_zero : q2EC2 a d (fun _ => 0) w1 .A = 0 := by
            unfold q2EC2 wbar2 what2; simp only [w1, pair, Product.other, mul_zero, sub_zero, add_zero]
            unfold wbbar1 at hwb
            rw [if_neg (fun h' => by linarith [h'.1]),
              if_neg (fun h' => by linarith [h'.2, hwB_bds.2, mul_nonneg hd0 hwA])]
          rw [hs1_zero, mul_zero, zero_add]
          have : profit2FOC a d 0 (invDevB a d h) = devProfit a d h 0 := by unfold devProfit; ring
          rw [this]; exact le_trans (hthr.2.2.2.1 h 0) hPiDev_le
    · exact unilateral_dev_reg1_IA_pos ha hd0 hd1 hh0 hhb hwA hI hKKT hIApos hs1_of_wb

/-! ### 7. Matching Table 2 SSI outcome -/

lemma matchesSSI_of_eq {a d h : ℝ} (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1)
    (hh0 : 0 ≤ h) (hh : h < hSSI a d) {σ : SSProfile} (hσ : SSIEq a d h σ) :
    MatchesSSI a d h (σ.outcome a d h) ∧ ∀ i, 0 < (σ.outcome a d h).inv i := by
  have hthr := ssi_threshold a d ha hd0 hd1
  have hhb : h < hbarSS a d := lt_of_lt_of_le hh hthr.2.2.2.2.2.2.2.2.2.2.1
  have hwB_bds := w1SSI_pos_and_lt ha hd0 hd1 hh0 hhb.le
  have hinv_pos : 0 < invSSI a d h := by rw [← invFOC_at_w1SSI a d h hd0 hd1]; exact (hthr.1 h).mpr hhb
  have hinv_lt : invSSI a d h < Ibar a d (invSSI a d h) := invSSI_lt_Ibar ha hd0 hd1 hh0
  have hw1_eq : σ.w1 = pair (w1SSI a d h) (w1SSI a d h) :=
    funext fun i => by cases i <;> unfold SSProfile.w1 pair <;> [exact hσ.2.1; exact hσ.2.2]
  have hw1_nn : Nonneg σ.w1 := fun i => by rw [hw1_eq]; cases i <;> exact hwB_bds.1.le
  have h1b := hσ.1.2.2.1 σ.w1 hw1_nn
  have hp1 := period1_sales_unique ha hd0 hd1 hσ.1.1 hσ.1.2.1 hw1_nn h1b
  have huniq_inv := unique_GActual_max_of_KKT (h := h) (w1 := σ.w1) hd0 hd1 hinv_lt.le hinv_lt.le
    (by rw [hw1_eq]; simp only [pair]; rw [← invFOC_at_w1SSI a d h hd0 hd1, grad_at_invFOC a d h _ _ hd0 hd1])
    (by rw [hw1_eq]; simp only [pair]; rw [← invFOC_at_w1SSI a d h hd0 hd1, grad_at_invFOC a d h _ _ hd0 hd1])
    (by rw [hw1_eq]; simp only [pair]; rw [← invFOC_at_w1SSI a d h hd0 hd1, grad_at_invFOC a d h _ _ hd0 hd1, zero_mul])
    (by rw [hw1_eq]; simp only [pair]; rw [← invFOC_at_w1SSI a d h hd0 hd1, grad_at_invFOC a d h _ _ hd0 hd1, zero_mul])
  have hinv_eq : (σ.resp1 σ.w1).inv = pair (invSSI a d h) (invSSI a d h) := by
    have hnn_p : Nonneg (pair (invSSI a d h) (invSSI a d h)) := fun i => by cases i <;> exact hinv_pos.le
    exact (huniq_inv _ (fun i => (h1b.1 i).2)).2 (le_antisymm (huniq_inv _ (fun i => (h1b.1 i).2)).1 (hp1.2 _ hnn_p))
  have hs1_eq : (σ.resp1 σ.w1).s1 = pair (s1SSI a d h) (s1SSI a d h) := by
    rw [hp1.1, hw1_eq]
    have hwb : w1SSI a d h ≤ a * (1 - d) + d * w1SSI a d h := by linarith [hwB_bds.2, mul_nonneg hd0 hwB_bds.1.le]
    funext i; unfold q2EC2 wbar2 pair; cases i <;> simp only [Product.other, mul_zero, sub_zero] <;>
      rw [if_pos ⟨hwb, hwb⟩] <;> exact s1EC6_at_w1SSI a d h hd0 hd1
  have h2_out := stage2_outcome_eq ha hd0 hd1 hσ.1.1 hσ.1.2.1 (fun i => (h1b.1 i).2)
  have hq2_eq : ∀ i, σ.resp2 (σ.resp1 σ.w1).inv (price2Fun σ.price2 (σ.resp1 σ.w1).inv) i = q2SSI a d h := fun i => by
    rw [h2_out.1, hinv_eq]
    have hsp := (eval_wEC4_q2Star a hd0 hd1 (pair (invSSI a d h) (invSSI a d h)) i).1
    cases i <;> simp only [pair, Product.other] at hsp ⊢ <;>
      rw [(hsp ⟨hinv_lt, hinv_lt⟩).2, q1Lin_at_invSSI a d h hd0 hd1]
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h1m : 1 - d ≠ 0 := by linarith
  have h1p : 1 + d ≠ 0 := by linarith
  have hw2_eq : ∀ i, price2Fun σ.price2 (σ.resp1 σ.w1).inv i = w2SSI a d h := fun i => by
    have hpay := h2_out.2.1 i; rw [hq2_eq i] at hpay
    have hq2_pos : 0 < q2SSI a d h := by
      rw [← q1Lin_at_invSSI a d h hd0 hd1]; unfold q1Lin; exact div_pos (by linarith) (by nlinarith)
    have hpi2 : pi2Star a d (σ.resp1 σ.w1).inv i = w2SSI a d h * q2SSI a d h := by
      unfold pi2Star; rw [hinv_eq]
      have hsp := (eval_wEC4_q2Star a hd0 hd1 (pair (invSSI a d h) (invSSI a d h)) i).1
      cases i <;> simp only [pair, Product.other] at hsp ⊢ <;>
        (rcases hsp ⟨hinv_lt, hinv_lt⟩ with ⟨hw, hq⟩; rw [hw, hq, q1Lin_at_invSSI a d h hd0 hd1];
          unfold q2SSI w2SSI; field_simp; ring)
    rw [hpi2] at hpay; exact mul_right_cancel₀ hq2_pos.ne' hpay
  have hq1_id : s1SSI a d h + invSSI a d h = q1SSI a d h := by unfold s1SSI invSSI q1SSI; field_simp; ring
  have hs2_id : q2SSI a d h + invSSI a d h = s2SSI a d h := by unfold q2SSI invSSI s2SSI; field_simp; ring
  have hsumq_id : q1SSI a d h + q2SSI a d h = sumqSSI a d h := by unfold q1SSI q2SSI sumqSSI; field_simp; ring
  have hPi_id : w1SSI a d h * q1SSI a d h + w2SSI a d h * q2SSI a d h = PiSSI a d h := by
    unfold w1SSI q1SSI w2SSI q2SSI PiSSI Yc; field_simp; ring
  have hpi_id : 2 * ((a - s1SSI a d h - d * s1SSI a d h) * s1SSI a d h - w1SSI a d h * q1SSI a d h -
      h * invSSI a d h + (a - s2SSI a d h - d * s2SSI a d h) * s2SSI a d h -
      w2SSI a d h * q2SSI a d h) = piSSI a d h := by
    unfold s1SSI w1SSI q1SSI invSSI s2SSI w2SSI q2SSI piSSI Xc; field_simp; unfold D; ring
  have hw1_i : ∀ i, σ.w1 i = w1SSI a d h := fun i => by rw [hw1_eq]; cases i <;> rfl
  have hs1_i : ∀ i, (σ.resp1 σ.w1).s1 i = s1SSI a d h := fun i => by rw [hs1_eq]; cases i <;> rfl
  have hinv_i : ∀ i, (σ.resp1 σ.w1).inv i = invSSI a d h := fun i => by rw [hinv_eq]; cases i <;> rfl
  refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
  · unfold SSProfile.outcome outcomeOf pricesAfter planAfter supplierProfit; simp only [Plan.q1, Plan.s2]
    refine ⟨hw1_i i, hw2_eq i, ?_, hq2_eq i, hs1_i i, ?_, ?_, hinv_i i, ?_⟩
    · rw [hs1_i i, hinv_i i, hq1_id]
    · rw [hq2_eq i, hinv_i i, hs2_id]
    · rw [hs1_i i, hinv_i i, hq1_id, hq2_eq i, hsumq_id]
    · rw [hw1_i i, hs1_i i, hinv_i i, hq1_id, hw2_eq i, hq2_eq i, hPi_id]
  · unfold SSProfile.outcome outcomeOf pricesAfter planAfter resellerProfit resellerTerm marketPrice
    simp only [Plan.q1, Plan.s2, Product.other]
    rw [hw1_i .A, hw1_i .B, hw2_eq .A, hw2_eq .B, hs1_i .A, hs1_i .B, hinv_i .A, hinv_i .B,
      hq2_eq .A, hq2_eq .B, hq1_id, hs2_id]; linarith [hpi_id]
  · unfold SSProfile.outcome outcomeOf planAfter; simp only; rw [hinv_i i]; exact hinv_pos

end LongShortSI.Prop1iAux

theorem solution (a d h : ℝ) (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) (hh0 : 0 ≤ h)
    (hh : h < hSSI a d) :
    (∃ σ : SSProfile, SSIEq a d h σ) ∧
    ∀ σ : SSProfile, SSIEq a d h σ →
      MatchesSSI a d h (σ.outcome a d h) ∧ ∀ i, 0 < (σ.outcome a d h).inv i := by
  classical
  open LongShortSI.Prop1iAux in
  refine ⟨?_, fun σ hσ => matchesSSI_of_eq ha hd0 hd1 hh0 hh hσ⟩
  have hthr := ssi_threshold a d ha hd0 hd1
  have hhb : h < hbarSS a d := lt_of_lt_of_le hh hthr.2.2.2.2.2.2.2.2.2.2.1
  have hwB_bds := w1SSI_pos_and_lt ha hd0 hd1 hh0 hhb.le
  let resp2 : (Product → ℝ) → (Product → ℝ) → (Product → ℝ) := q2EC2 a d
  let price2 : (Product → ℝ) → ℝ≥0 × ℝ≥0 := fun I => ((wEC4 a d I .A).toNNReal, (wEC4 a d I .B).toNNReal)
  have h2b : Stage2bOptimal a d resp2 := fun I hI w2 hw2 => by
    have h1 := lemma_EC_1 a d ha hd0 hd1 I w2 hI hw2; exact ⟨h1.1, h1.2.1⟩
  have h2a : Stage2aNash resp2 price2 := fun I hI => by
    have h2 := lemma_EC_2 a d ha hd0 hd1 resp2 h2b
    by_cases hex : ∃ i, I i < a / (2 * (1 + d))
    · exact (h2.2.2 I hI hex).2.2.1
    · push Not at hex
      have hzero := h2.2.1 I hI hex
      refine ⟨fun yA => ?_, fun yB => ?_⟩
      · unfold stage2Payoff
        rw [hzero (pair (yA : ℝ) ((price2 I).2 : ℝ)) (fun i => by cases i <;> exact NNReal.coe_nonneg _) .A,
          hzero (pair ((price2 I).1 : ℝ) ((price2 I).2 : ℝ)) (fun i => by cases i <;> exact NNReal.coe_nonneg _) .A,
          mul_zero, mul_zero]
      · unfold stage2Payoff
        rw [hzero (pair ((price2 I).1 : ℝ) (yB : ℝ)) (fun i => by cases i <;> exact NNReal.coe_nonneg _) .B,
          hzero (pair ((price2 I).1 : ℝ) ((price2 I).2 : ℝ)) (fun i => by cases i <;> exact NNReal.coe_nonneg _) .B,
          mul_zero, mul_zero]
  let resp1 : (Product → ℝ) → Stock := fun w1 =>
    if hw1 : Nonneg w1 then
      ⟨q2EC2 a d (fun _ => 0) w1, Classical.choose (exists_GActual_max ha hd0 hd1 hh0 hw1)⟩
    else ⟨fun _ => 0, fun _ => 0⟩
  have h1b : ∀ w1 : Product → ℝ, Nonneg w1 → Period1BestResponse a d h resp2 price2 w1 (resp1 w1) := by
    intro w1 hw1
    have hspec := Classical.choose_spec (exists_GActual_max ha hd0 hd1 hh0 hw1)
    have h1 := lemma_EC_1 a d ha hd0 hd1 (fun _ => 0) w1 (fun _ => le_rfl) hw1
    have hy_feas : (resp1 w1).Feasible := by simp only [resp1, dif_pos hw1]; exact fun i => ⟨h1.1 i, hspec.1 i⟩
    refine ⟨hy_feas, fun z hz => ?_⟩
    rw [ssResellerTotal_decomp ha hd0 hd1 h2b h2a w1 hz, ssResellerTotal_decomp ha hd0 hd1 h2b h2a w1 hy_feas]
    simp only [resp1, dif_pos hw1]
    linarith [h1.2.1 z.s1 (fun i => (hz i).1), hspec.2 z.inv (fun i => (hz i).2)]
  let wstar : ℝ≥0 := (w1SSI a d h).toNNReal
  have hwstar_coe : (wstar : ℝ) = w1SSI a d h := Real.coe_toNNReal _ hwB_bds.1.le
  let σ : SSProfile := ⟨wstar, wstar, resp1, price2, resp2⟩
  have hpay_eq : ∀ i, σ.payoff i wstar wstar = PiSSI a d h := fun i => by
    have hw1_nn : Nonneg (pair (w1SSI a d h) (w1SSI a d h)) := fun j => by cases j <;> exact hwB_bds.1.le
    have h1b_eq := h1b (pair (w1SSI a d h) (w1SSI a d h)) hw1_nn
    have hp1 := period1_sales_unique ha hd0 hd1 h2b h2a hw1_nn h1b_eq
    have hinv_pos : 0 < invSSI a d h := by rw [← invFOC_at_w1SSI a d h hd0 hd1]; exact (hthr.1 h).mpr hhb
    have hinv_lt : invSSI a d h < Ibar a d (invSSI a d h) := invSSI_lt_Ibar ha hd0 hd1 hh0
    have huniq_inv := unique_GActual_max_of_KKT (h := h) (w1 := pair (w1SSI a d h) (w1SSI a d h))
      hd0 hd1 hinv_lt.le hinv_lt.le
      (by simp only [pair]; rw [← invFOC_at_w1SSI a d h hd0 hd1, grad_at_invFOC a d h _ _ hd0 hd1])
      (by simp only [pair]; rw [← invFOC_at_w1SSI a d h hd0 hd1, grad_at_invFOC a d h _ _ hd0 hd1])
      (by simp only [pair]; rw [← invFOC_at_w1SSI a d h hd0 hd1, grad_at_invFOC a d h _ _ hd0 hd1, zero_mul])
      (by simp only [pair]; rw [← invFOC_at_w1SSI a d h hd0 hd1, grad_at_invFOC a d h _ _ hd0 hd1, zero_mul])
    have hinv_eq : (resp1 (pair (w1SSI a d h) (w1SSI a d h))).inv = pair (invSSI a d h) (invSSI a d h) := by
      have hnn_p : Nonneg (pair (invSSI a d h) (invSSI a d h)) := fun j => by cases j <;> exact hinv_pos.le
      exact (huniq_inv _ (fun j => (h1b_eq.1 j).2)).2 (le_antisymm (huniq_inv _ (fun j => (h1b_eq.1 j).2)).1 (hp1.2 _ hnn_p))
    have hs1_eq : (resp1 (pair (w1SSI a d h) (w1SSI a d h))).s1 = pair (s1SSI a d h) (s1SSI a d h) := by
      rw [hp1.1]
      have hwb : w1SSI a d h ≤ a * (1 - d) + d * w1SSI a d h := by linarith [hwB_bds.2, mul_nonneg hd0 hwB_bds.1.le]
      funext j; unfold q2EC2 wbar2 pair; cases j <;> simp only [Product.other, mul_zero, sub_zero] <;>
        rw [if_pos ⟨hwb, hwb⟩] <;> exact s1EC6_at_w1SSI a d h hd0 hd1
    have h2_out := stage2_outcome_eq ha hd0 hd1 h2b h2a (fun j => (h1b_eq.1 j).2)
    unfold SSProfile.payoff supplierProfit pricesAfter planAfter Plan.q1
    simp only [σ, hwstar_coe]; rw [h2_out.2.1 i, hs1_eq, hinv_eq]
    have hsp := (eval_wEC4_q2Star a hd0 hd1 (pair (invSSI a d h) (invSSI a d h)) i).1
    have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
    have h1m : 1 - d ≠ 0 := by linarith
    have h1p : 1 + d ≠ 0 := by linarith
    have hpi2 : pi2Star a d (pair (invSSI a d h) (invSSI a d h)) i = w2SSI a d h * q2SSI a d h := by
      unfold pi2Star; cases i <;> simp only [pair, Product.other] at hsp ⊢ <;>
        (rcases hsp ⟨hinv_lt, hinv_lt⟩ with ⟨hw, hq⟩; rw [hw, hq, q1Lin_at_invSSI a d h hd0 hd1];
          unfold q2SSI w2SSI; field_simp; ring)
    rw [hpi2]
    have hPi : w1SSI a d h * (s1SSI a d h + invSSI a d h) + w2SSI a d h * q2SSI a d h = PiSSI a d h := by
      unfold w1SSI s1SSI invSSI w2SSI q2SSI PiSSI Yc; field_simp; ring
    cases i <;> simp only [pair] <;> exact hPi
  have hNash : CompetingChains.Cournot.IsPureNash (σ.payoff .A) (σ.payoff .B) wstar wstar := by
    constructor
    · intro yA; rw [hpay_eq .A]
      have hw1_nn : Nonneg (pair (yA : ℝ) (w1SSI a d h)) :=
        fun j => by cases j <;> simp only [pair] <;> [exact NNReal.coe_nonneg _; exact hwB_bds.1.le]
      have h1b_y := h1b (pair (yA : ℝ) (w1SSI a d h)) hw1_nn
      have hp1 := period1_sales_unique ha hd0 hd1 h2b h2a hw1_nn h1b_y
      have h2_out := stage2_outcome_eq ha hd0 hd1 h2b h2a (fun j => (h1b_y.1 j).2)
      unfold SSProfile.payoff supplierProfit pricesAfter planAfter Plan.q1; simp only [σ, hwstar_coe]
      rw [h2_out.2.1 .A, hp1.1]
      exact unilateral_dev_le_PiSSI ha hd0 hd1 hh0 hh (NNReal.coe_nonneg yA) (fun j => (h1b_y.1 j).2) hp1.2
    · intro yB; rw [hpay_eq .B]
      have hw1_nn : Nonneg (pair (w1SSI a d h) (yB : ℝ)) :=
        fun j => by cases j <;> simp only [pair] <;> [exact hwB_bds.1.le; exact NNReal.coe_nonneg _]
      have h1b_y := h1b (pair (w1SSI a d h) (yB : ℝ)) hw1_nn
      have hp1 := period1_sales_unique ha hd0 hd1 h2b h2a hw1_nn h1b_y
      have h2_out := stage2_outcome_eq ha hd0 hd1 h2b h2a (fun j => (h1b_y.1 j).2)
      let Iswap : Product → ℝ := fun j => (resp1 (pair (w1SSI a d h) (yB : ℝ))).inv j.other
      have hR2_sym : ∀ I : Product → ℝ, R2Star a d (fun j => I j.other) = R2Star a d I := fun I => by
        rw [R2Star_eq_R4_add_quad a hd0 hd1, R2Star_eq_R4_add_quad a hd0 hd1]
        have hqA : q2Star a d (fun j => I j.other) .A = q2Star a d I .B := by
          rw [q2Star_eq_minmax a hd0 hd1, q2Star_eq_minmax a hd0 hd1]; rfl
        have hqB : q2Star a d (fun j => I j.other) .B = q2Star a d I .A := by
          rw [q2Star_eq_minmax a hd0 hd1, q2Star_eq_minmax a hd0 hd1]; rfl
        rw [hqA, hqB]; unfold R4; simp only [Product.other]; ring
      have hmax_swap : ∀ J : Product → ℝ, Nonneg J →
          GActual a d h (pair (yB : ℝ) (w1SSI a d h)) J ≤ GActual a d h (pair (yB : ℝ) (w1SSI a d h)) Iswap := by
        intro J hJ
        have hle := hp1.2 (fun j => J j.other) (fun j => hJ j.other)
        unfold GActual at hle ⊢
        rw [hR2_sym J] at hle
        rw [show Iswap = (fun j => (resp1 (pair (w1SSI a d h) (yB : ℝ))).inv j.other) from rfl,
          hR2_sym (resp1 (pair (w1SSI a d h) (yB : ℝ))).inv]
        simp only [pair, Product.other] at hle ⊢; linarith
      have hbound := unilateral_dev_le_PiSSI ha hd0 hd1 hh0 hh (NNReal.coe_nonneg yB) (fun j => (h1b_y.1 j.other).2) hmax_swap
      have hs1_swap : q2EC2 a d (fun _ => 0) (pair (w1SSI a d h) (yB : ℝ)) .B =
          q2EC2 a d (fun _ => 0) (pair (yB : ℝ) (w1SSI a d h)) .A := by
        unfold q2EC2 wbar2 what2 pair; simp only [Product.other]; rfl
      have hpi2_swap : pi2Star a d (resp1 (pair (w1SSI a d h) (yB : ℝ))).inv .B = pi2Star a d Iswap .A := by
        unfold pi2Star q2Star q2EC2 wEC4 wbar2 what2 Iswap; simp only [Product.other]; rfl
      unfold SSProfile.payoff supplierProfit pricesAfter planAfter Plan.q1; simp only [σ, hwstar_coe]
      rw [h2_out.2.1 .B, hp1.1, hs1_swap, hpi2_swap]; exact hbound
  exact ⟨σ, ⟨h2b, h2a, h1b, hNash⟩, hwstar_coe, hwstar_coe⟩
