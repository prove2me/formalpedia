-- Prove2me | solution 1 for LongShortSI.ssi_threshold
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T20:17:23.22891+00:00
-- url     : https://prove2.me/submissions/a9582d40-0655-472d-a499-f58d413d1e5e

import Mathlib
import Definitions.hex_26.hex_77.Def_LongShortSI_Model
import Definitions.hex_ec.hex_97.Def_LongShortSI_ClosedForms

open scoped NNReal
open LongShortSI

namespace LongShortSI.SSIAux

/-! ### Auxiliary polynomials and positivity on `[0, 1)` via Bernstein expansions -/

def Q2 (d : ℝ) : ℝ :=
  176256 - d ^ 2 * (83808 + d * (6480 - d * (17820 + d * (2448
    - d * (2241 + d * (300 - d * (162 + d * (12 - 5 * d))))))))

def P1 (d : ℝ) : ℝ :=
  176256 - d ^ 2 * (47088 + d * (32184 - d * (12168 + d * (9090 - d * (2445
    + d * (819 - d * (213 + d * (23 - 6 * d))))))))

def C0i (d : ℝ) : ℝ :=
  176256 - 10368 * d ^ 2 - 57888 * d ^ 3 + 8964 * d ^ 4 + 13284 * d ^ 5
    - 2505 * d ^ 6 - 918 * d ^ 7 + 183 * d ^ 8 + 20 * d ^ 9 - 4 * d ^ 10

def rad (d : ℝ) : ℝ := 153 - 27 * d ^ 2 + d ^ 4

def mb (d : ℝ) : ℝ := 30 - d * (9 + d * (3 - d))

def nb (d : ℝ) : ℝ := 30 - d * (9 + d)

def PhiQuad (a d h : ℝ) : ℝ :=
  Q2 d * (2 - d) ^ 4 * h ^ 2 - 2 * (2 - d) ^ 2 * (1 - d) * P1 d * a * h +
    (1 - d) ^ 2 * C0i d * a ^ 2

lemma D_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < D d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : D d = 102 * (1 - d) ^ 4 + 327 * d * (1 - d) ^ 3 + 378 * d ^ 2 * (1 - d) ^ 2 +
      191 * d ^ 3 * (1 - d) + 36 * d ^ 4 := by unfold D; ring
  rw [hB]; positivity

lemma Q2_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < Q2 d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : Q2 d = 176256 * (1 - d) ^ 10 + 1762560 * d * (1 - d) ^ 9 +
      7847712 * d ^ 2 * (1 - d) ^ 8 + 20473776 * d ^ 3 * (1 - d) ^ 7 +
      34639596 * d ^ 4 * (1 - d) ^ 6 + 39696552 * d ^ 5 * (1 - d) ^ 5 +
      31197699 * d ^ 6 * (1 - d) ^ 4 + 16602288 * d ^ 7 * (1 - d) ^ 3 +
      5726412 * d ^ 8 * (1 - d) ^ 2 + 1156368 * d ^ 9 * (1 - d) + 103864 * d ^ 10 := by
    unfold Q2; ring
  rw [hB]; positivity

lemma rad_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < rad d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : rad d = 153 * (1 - d) ^ 4 + 612 * d * (1 - d) ^ 3 + 891 * d ^ 2 * (1 - d) ^ 2 +
      558 * d ^ 3 * (1 - d) + 127 * d ^ 4 := by unfold rad; ring
  rw [hB]; positivity

lemma mb_pos {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) : 0 < mb d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : mb d = 30 * (1 - d) ^ 3 + 81 * d * (1 - d) ^ 2 + 69 * d ^ 2 * (1 - d) +
      19 * d ^ 3 := by unfold mb; ring
  rw [hB]; positivity

lemma P1_sub_Q2_pos {d : ℝ} (hdpos : 0 < d) (hd1 : d < 1) : 0 < P1 d - Q2 d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : P1 d - Q2 d = d ^ 2 * (36720 * (1 - d) ^ 8 + 268056 * d * (1 - d) ^ 7 +
      842580 * d ^ 2 * (1 - d) ^ 6 + 1489266 * d ^ 3 * (1 - d) ^ 5 +
      1618986 * d ^ 4 * (1 - d) ^ 4 + 1108725 * d ^ 5 * (1 - d) ^ 3 +
      467286 * d ^ 6 * (1 - d) ^ 2 + 110870 * d ^ 7 * (1 - d) + 11344 * d ^ 8) := by
    unfold P1 Q2; ring
  rw [hB]; positivity

lemma q_ni_pos {d : ℝ} (hdpos : 0 < d) (hd1 : d < 1) : 0 < Q2 d - 2 * P1 d + C0i d := by
  have h1 : 0 < 1 - d := by linarith
  have hB : Q2 d - 2 * P1 d + C0i d = d ^ 4 * (2448 * (1 - d) ^ 6 + 12240 * d * (1 - d) ^ 5 +
      24624 * d ^ 2 * (1 - d) ^ 4 + 25476 * d ^ 3 * (1 - d) ^ 3 + 14283 * d ^ 4 * (1 - d) ^ 2 +
      4108 * d ^ 5 * (1 - d) + 472 * d ^ 6) := by
    unfold Q2 P1 C0i; ring
  rw [hB]; positivity

lemma neg_q_bar_pos {d : ℝ} (hdpos : 0 < d) (hd1 : d < 1) :
    0 < -(Q2 d * nb d ^ 2 - 2 * P1 d * nb d * mb d + C0i d * mb d ^ 2) := by
  have h1 : 0 < 1 - d := by linarith
  have hB : -(Q2 d * nb d ^ 2 - 2 * P1 d * nb d * mb d + C0i d * mb d ^ 2) =
      d ^ 4 * (1498176 * (1 - d) ^ 12 + 15598656 * d * (1 - d) ^ 11 +
        73665072 * d ^ 2 * (1 - d) ^ 10 + 208744992 * d ^ 3 * (1 - d) ^ 9 +
        395532972 * d ^ 4 * (1 - d) ^ 8 + 528298308 * d ^ 5 * (1 - d) ^ 7 +
        510394977 * d ^ 6 * (1 - d) ^ 6 + 359641632 * d ^ 7 * (1 - d) ^ 5 +
        183577758 * d ^ 8 * (1 - d) ^ 4 + 66250932 * d ^ 9 * (1 - d) ^ 3 +
        16057033 * d ^ 10 * (1 - d) ^ 2 + 2348280 * d ^ 11 * (1 - d) +
        156816 * d ^ 12) := by
    unfold Q2 P1 C0i nb mb; ring
  rw [hB]; positivity

/-! ### Exact algebraic reductions for `invFOC`, `PiFOC`, `PiDev`, and `wDev - wbarSS1` -/

lemma invFOC_at_w1SSI (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    invFOC a d h (w1SSI a d h) (w1SSI a d h) = invSSI a d h := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h1md : 1 - d ≠ 0 := by linarith
  have h1pd : 1 + d ≠ 0 := by linarith
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h3md : 3 - d ≠ 0 := by linarith
  have h9d2 : 9 - d ^ 2 ≠ 0 := by nlinarith
  unfold invFOC w1SSI invSSI
  field_simp
  unfold D; ring

lemma s1EC6_at_w1SSI (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    s1EC6 a d (w1SSI a d h) (w1SSI a d h) = s1SSI a d h := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h1pd : 1 + d ≠ 0 := by linarith
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  unfold s1EC6 w1SSI s1SSI
  field_simp
  unfold D; ring

lemma w2FOC_at_invSSI (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    w2FOC a d (invSSI a d h) (invSSI a d h) = w2SSI a d h := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h1md : 1 - d ≠ 0 := by linarith
  have h1pd : 1 + d ≠ 0 := by linarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  unfold w2FOC invSSI w2SSI
  field_simp
  unfold D; ring

lemma q2FOC_at_invSSI (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    q2FOC a d (invSSI a d h) (w2SSI a d h) (w2SSI a d h) = q2SSI a d h := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h1md : 1 - d ≠ 0 := by linarith
  have h1pd : 1 + d ≠ 0 := by linarith
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  unfold q2FOC invSSI w2SSI q2SSI
  field_simp
  unfold D; ring

lemma PiFOC_eq_PiSSI (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    PiFOC a d h = PiSSI a d h := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h1md : 1 - d ≠ 0 := by linarith
  have h1pd : 1 + d ≠ 0 := by linarith
  unfold PiFOC profitSSI profit2FOC
  rw [s1EC6_at_w1SSI a d h hd0 hd1, invFOC_at_w1SSI a d h hd0 hd1,
    w2FOC_at_invSSI a d h hd0 hd1, q2FOC_at_invSSI a d h hd0 hd1]
  unfold w1SSI s1SSI invSSI w2SSI q2SSI PiSSI Yc
  field_simp
  ring

lemma wDev_eq_mid (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    wDev a d h = (a * (1 - d) + d * w1SSI a d h) / 2 := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h2D : 204 - 2 * d * (81 - d * (9 + 2 * (4 - d) * d)) = 2 * D d := by unfold D; ring
  unfold wDev w1SSI
  rw [h2D]
  field_simp
  unfold D; ring

lemma Phi_eq_PhiQuad (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    PiFOC a d h - PiDev a d h =
      PhiQuad a d h / (8 * (1 - d) * (1 + d) * (12 - d ^ 2) ^ 2 * D d ^ 2) := by
  have hD : D d ≠ 0 := (D_pos hd0 hd1).ne'
  have h1md : 1 - d ≠ 0 := by linarith
  have h1pd : 1 + d ≠ 0 := by linarith
  have h1d2 : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h4d2 : 4 - d ^ 2 ≠ 0 := by nlinarith
  have h12d2 : 12 - d ^ 2 ≠ 0 := by nlinarith
  rw [PiFOC_eq_PiSSI a d h hd0 hd1]
  unfold PiDev devProfit profit2FOC
  rw [wDev_eq_mid a d h hd0 hd1]
  have hterm1 : (a * (1 - d) + d * w1SSI a d h) / 2 *
      s1EC6 a d ((a * (1 - d) + d * w1SSI a d h) / 2) (w1SSI a d h) =
      (a * (1 - d) + d * w1SSI a d h) ^ 2 / (8 * (1 - d ^ 2)) := by
    unfold s1EC6; field_simp; ring
  have hterm2 : w2FOC a d 0 (invDevB a d h) *
      q2FOC a d 0 (w2FOC a d 0 (invDevB a d h)) (w2FOC a d (invDevB a d h) 0) =
      w2FOC a d 0 (invDevB a d h) ^ 2 / (2 * (1 - d ^ 2)) := by
    unfold q2FOC w2FOC; field_simp; ring
  rw [hterm1, hterm2]
  have hw2_0 : w2FOC a d 0 (invDevB a d h) =
      (1 - d) * (a * (2 + d) - 2 * (1 + d) * d * invDevB a d h) / (4 - d ^ 2) := by
    unfold w2FOC; ring
  rw [hw2_0]
  unfold PiSSI Yc invDevB w1SSI PhiQuad Q2 P1 C0i
  field_simp
  unfold D; ring

/-- Exact discriminant factorization of `PhiQuad`. -/
lemma PhiQuad_completed_square (a d h : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    PhiQuad a d h =
      Q2 d * (2 - d) ^ 4 *
        ((h - a * (1 - d) * P1 d / ((2 - d) ^ 2 * Q2 d)) ^ 2 -
          (a * (1 - d) * (2 * d ^ 2 * (12 - d ^ 2) * D d * Real.sqrt (rad d)) /
            ((2 - d) ^ 2 * Q2 d)) ^ 2) := by
  have hQ : Q2 d ≠ 0 := (Q2_pos hd0 hd1).ne'
  have h2md : 2 - d ≠ 0 := by linarith
  have hrad : 0 ≤ rad d := (rad_pos hd0 hd1).le
  have hsq : Real.sqrt (rad d) ^ 2 = rad d := Real.sq_sqrt hrad
  have hdisc : P1 d ^ 2 - (2 * d ^ 2 * (12 - d ^ 2) * D d) ^ 2 * rad d = Q2 d * C0i d := by
    unfold P1 Q2 C0i D rad; ring
  have hRsq : (a * (1 - d) * (2 * d ^ 2 * (12 - d ^ 2) * D d * Real.sqrt (rad d)) /
      ((2 - d) ^ 2 * Q2 d)) ^ 2 =
      (a * (1 - d) * (2 * d ^ 2 * (12 - d ^ 2) * D d)) ^ 2 * rad d /
        ((2 - d) ^ 2 * Q2 d) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, hsq]; ring
  rw [hRsq]
  unfold PhiQuad
  field_simp
  linear_combination -((1 - d) ^ 2 * a ^ 2) * hdisc

lemma hSSI_eq_rmid_sub_R (a d : ℝ) :
    hSSI a d =
      a * (1 - d) * P1 d / ((2 - d) ^ 2 * Q2 d) -
        a * (1 - d) * (2 * d ^ 2 * (12 - d ^ 2) * D d * Real.sqrt (rad d)) /
          ((2 - d) ^ 2 * Q2 d) := by
  unfold hSSI Pc P1 Q2 rad
  ring

end LongShortSI.SSIAux

theorem solution (a d : ℝ) (ha : 0 < a) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    (∀ h, 0 < invFOC a d h (w1SSI a d h) (w1SSI a d h) ↔ h < hbarSS a d) ∧
    invFOC a d (hbarSS a d) (w1SSI a d (hbarSS a d)) (w1SSI a d (hbarSS a d)) = 0 ∧
    invFOC a d (hSSNI a d) (wLL a d) (wLL a d) = 0 ∧
    (∀ h w, devProfit a d h w ≤ devProfit a d h (wDev a d h)) ∧
    ConvexOn ℝ Set.univ (fun h => PiFOC a d h - PiDev a d h) ∧
    PiFOC a d (hSSI a d) - PiDev a d (hSSI a d) = 0 ∧
    (0 < d → ∀ h, h < hbarSS a d → PiFOC a d h - PiDev a d h = 0 → h = hSSI a d) ∧
    (0 < d → deriv (fun h => PiFOC a d h - PiDev a d h) (hSSI a d) < 0) ∧
    (∀ h, hSSI a d < h → wbarSS1 a d h (w1SSI a d h) < wDev a d h) ∧
    hSSNI a d ≤ hSSI a d ∧ hSSI a d ≤ hbarSS a d ∧
    (0 < d → hSSNI a d < hSSI a d ∧ hSSI a d < hbarSS a d) := by
  open LongShortSI.SSIAux in
  have hDpos : 0 < D d := D_pos hd0 hd1
  have hQpos : 0 < Q2 d := Q2_pos hd0 hd1
  have hradpos : 0 < rad d := rad_pos hd0 hd1
  have hmbpos : 0 < mb d := mb_pos hd0 hd1
  have h1md : 0 < 1 - d := by linarith
  have h1pd : 0 < 1 + d := by linarith
  have h2md : 0 < 2 - d := by linarith
  have h1d2 : 0 < 1 - d ^ 2 := by nlinarith
  have h12d2 : 0 < 12 - d ^ 2 := by nlinarith
  -- Common quadratic parameters of Φ(h) = k * ((h - rmid)^2 - R^2)
  set denom : ℝ := 8 * (1 - d) * (1 + d) * (12 - d ^ 2) ^ 2 * D d ^ 2 with hdenom_def
  have hdenom_pos : 0 < denom := by rw [hdenom_def]; positivity
  set k : ℝ := Q2 d * (2 - d) ^ 4 / denom with hk_def
  have hk_pos : 0 < k := by rw [hk_def]; positivity
  set rmid : ℝ := a * (1 - d) * P1 d / ((2 - d) ^ 2 * Q2 d) with hrmid_def
  set R : ℝ := a * (1 - d) * (2 * d ^ 2 * (12 - d ^ 2) * D d * Real.sqrt (rad d)) /
      ((2 - d) ^ 2 * Q2 d) with hR_def
  have hR_nn : 0 ≤ R := by rw [hR_def]; positivity
  have hR_pos_of_d : 0 < d → 0 < R := fun hdpos => by
    rw [hR_def]; exact div_pos (mul_pos (mul_pos ha h1md) (by positivity)) (by positivity)
  have hSSI_eq : hSSI a d = rmid - R := hSSI_eq_rmid_sub_R a d
  have hPhi_eq : ∀ h, PiFOC a d h - PiDev a d h = k * ((h - rmid) ^ 2 - R ^ 2) := by
    intro h
    rw [Phi_eq_PhiQuad a d h hd0 hd1, PhiQuad_completed_square a d h hd0 hd1, hk_def, hdenom_def]
    ring
  -- Part 1 & 2: invFOC at w1SSI vs hbarSS
  have hinv_eq : ∀ h, invFOC a d h (w1SSI a d h) (w1SSI a d h) =
      (2 - d) ^ 2 * mb d / (2 * (1 - d) * (1 + d) * D d) * (hbarSS a d - h) := by
    intro h
    rw [invFOC_at_w1SSI a d h hd0 hd1]
    unfold invSSI hbarSS mb
    have h1 : 2 - d ≠ 0 := h2md.ne'
    have h2 : 1 - d ≠ 0 := h1md.ne'
    have h3 : 1 + d ≠ 0 := h1pd.ne'
    have h4 : D d ≠ 0 := hDpos.ne'
    have h5 : 30 - d * (9 + d * (3 - d)) ≠ 0 := hmbpos.ne'
    field_simp
    try ring
  have hinv_cpos : 0 < (2 - d) ^ 2 * mb d / (2 * (1 - d) * (1 + d) * D d) := by positivity
  have hP1 : ∀ h, 0 < invFOC a d h (w1SSI a d h) (w1SSI a d h) ↔ h < hbarSS a d := by
    intro h; rw [hinv_eq h]
    constructor
    · intro hpos; have := pos_of_mul_pos_right hpos hinv_cpos.le; linarith
    · intro hlt; exact mul_pos hinv_cpos (by linarith)
  have hP2 : invFOC a d (hbarSS a d) (w1SSI a d (hbarSS a d)) (w1SSI a d (hbarSS a d)) = 0 := by
    rw [hinv_eq (hbarSS a d)]; ring
  -- Part 3: invFOC at (hSSNI, wLL, wLL) = 0
  have hP3 : invFOC a d (hSSNI a d) (wLL a d) (wLL a d) = 0 := by
    unfold invFOC hSSNI wLL
    have h1 : 2 - d ≠ 0 := h2md.ne'
    have h2 : 3 - d ≠ 0 := by linarith
    have h3 : 9 - d ^ 2 ≠ 0 := by nlinarith
    have h4 : 1 - d ^ 2 ≠ 0 := h1d2.ne'
    field_simp; ring
  -- Part 4: wDev maximizes devProfit
  have hP4 : ∀ h w, devProfit a d h w ≤ devProfit a d h (wDev a d h) := by
    intro h w
    have hdiff : devProfit a d h (wDev a d h) - devProfit a d h w =
        (w - wDev a d h) ^ 2 / (2 * (1 - d ^ 2)) := by
      unfold devProfit s1EC6
      rw [wDev_eq_mid a d h hd0 hd1]
      field_simp [h1d2.ne']; ring
    have hnn : 0 ≤ (w - wDev a d h) ^ 2 / (2 * (1 - d ^ 2)) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  -- Part 5: Convexity of Φ in h
  have hP5 : ConvexOn ℝ Set.univ (fun h => PiFOC a d h - PiDev a d h) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst => ?_⟩
    simp only [smul_eq_mul]
    rw [hPhi_eq (s * x + t * y), hPhi_eq x, hPhi_eq y]
    have hId : s * (k * ((x - rmid) ^ 2 - R ^ 2)) + t * (k * ((y - rmid) ^ 2 - R ^ 2)) -
        k * ((s * x + t * y - rmid) ^ 2 - R ^ 2) =
        k * s * t * (x - y) ^ 2 := by
      have h1 : s * x + t * y - rmid = s * (x - rmid) + t * (y - rmid) := by
        calc s * x + t * y - rmid = s * x + t * y - (s + t) * rmid := by rw [hst, one_mul]
        _ = s * (x - rmid) + t * (y - rmid) := by ring
      rw [h1]
      calc s * (k * ((x - rmid) ^ 2 - R ^ 2)) + t * (k * ((y - rmid) ^ 2 - R ^ 2)) -
            k * ((s * (x - rmid) + t * (y - rmid)) ^ 2 - R ^ 2)
          = k * ((s + t - 1) * (-R ^ 2) + s * (1 - s) * (x - rmid) ^ 2 +
              t * (1 - t) * (y - rmid) ^ 2 - 2 * s * t * (x - rmid) * (y - rmid)) := by ring
      _ = k * (0 * (-R ^ 2) + s * t * (x - rmid) ^ 2 +
            t * s * (y - rmid) ^ 2 - 2 * s * t * (x - rmid) * (y - rmid)) := by
          rw [show s + t - 1 = 0 by linarith, show 1 - s = t by linarith, show 1 - t = s by linarith]
      _ = k * s * t * (x - y) ^ 2 := by ring
    have hnn : 0 ≤ k * s * t * (x - y) ^ 2 := by positivity
    linarith
  -- Part 6: Φ(hSSI) = 0
  have hP6 : PiFOC a d (hSSI a d) - PiDev a d (hSSI a d) = 0 := by
    rw [hPhi_eq, hSSI_eq]; ring
  -- Part 8: deriv Φ (hSSI) < 0 for d > 0
  have hP8 : 0 < d → deriv (fun h => PiFOC a d h - PiDev a d h) (hSSI a d) < 0 := by
    intro hdpos
    have hfun : (fun h => PiFOC a d h - PiDev a d h) =
        fun h => k * (((fun x : ℝ => x - rmid) * (fun x : ℝ => x - rmid)) h - R ^ 2) := by
      funext h; rw [hPhi_eq h]; simp [sq]
    rw [hfun]
    have h1 : HasDerivAt (fun h : ℝ => h - rmid) 1 (hSSI a d) := (hasDerivAt_id _).sub_const rmid
    have hderiv := ((h1.mul h1).sub_const (R ^ 2)).const_mul k
    rw [hderiv.deriv, hSSI_eq]
    have hRpos := hR_pos_of_d hdpos
    have : k * (1 * (rmid - R - rmid) + (rmid - R - rmid) * 1) = -2 * k * R := by ring
    rw [this]; nlinarith only [hk_pos, hRpos]
  -- Key inequalities for d > 0: Φ(hbarSS) < 0, Φ(hSSNI) > 0, hSSNI < rmid
  have hPhi_bar_neg : 0 < d → PiFOC a d (hbarSS a d) - PiDev a d (hbarSS a d) < 0 := by
    intro hdpos
    rw [Phi_eq_PhiQuad a d (hbarSS a d) hd0 hd1]
    apply div_neg_of_neg_of_pos _ hdenom_pos
    have hId : PhiQuad a d (hbarSS a d) =
        (1 - d) ^ 2 * a ^ 2 / mb d ^ 2 *
          (Q2 d * nb d ^ 2 - 2 * P1 d * nb d * mb d + C0i d * mb d ^ 2) := by
      unfold PhiQuad hbarSS nb mb
      have h1 : 2 - d ≠ 0 := h2md.ne'
      have h2 : 30 - d * (9 + d * (3 - d)) ≠ 0 := hmbpos.ne'
      field_simp; try ring
    rw [hId]
    have hpos1 : 0 < (1 - d) ^ 2 * a ^ 2 / mb d ^ 2 := by positivity
    have hneg2 := neg_q_bar_pos hdpos hd1
    nlinarith only [hpos1, hneg2]
  have hPhi_ni_pos : 0 < d → 0 < PiFOC a d (hSSNI a d) - PiDev a d (hSSNI a d) := by
    intro hdpos
    rw [Phi_eq_PhiQuad a d (hSSNI a d) hd0 hd1]
    apply div_pos _ hdenom_pos
    have hId : PhiQuad a d (hSSNI a d) = (1 - d) ^ 2 * a ^ 2 * (Q2 d - 2 * P1 d + C0i d) := by
      unfold PhiQuad hSSNI
      have h1 : 2 - d ≠ 0 := h2md.ne'
      field_simp; try ring
    rw [hId]
    have hpos1 : 0 < (1 - d) ^ 2 * a ^ 2 := by positivity
    exact mul_pos hpos1 (q_ni_pos hdpos hd1)
  have hSSNI_lt_rmid : 0 < d → hSSNI a d < rmid := by
    intro hdpos
    have hId : rmid - hSSNI a d = a * (1 - d) * (P1 d - Q2 d) / ((2 - d) ^ 2 * Q2 d) := by
      rw [hrmid_def]; unfold hSSNI
      field_simp [h2md.ne', hQpos.ne']; try ring
    have hpos : 0 < a * (1 - d) * (P1 d - Q2 d) / ((2 - d) ^ 2 * Q2 d) :=
      div_pos (mul_pos (mul_pos ha h1md) (P1_sub_Q2_pos hdpos hd1)) (by positivity)
    linarith
  -- Deduce strict ordering for d > 0: hSSNI < hSSI < hbarSS < rmid + R
  have hStrict : 0 < d → hSSNI a d < hSSI a d ∧ hSSI a d < hbarSS a d ∧ hbarSS a d < rmid + R := by
    intro hdpos
    have hRpos := hR_pos_of_d hdpos
    have hbar_neg := hPhi_bar_neg hdpos
    rw [hPhi_eq] at hbar_neg
    have hbar_sq : (hbarSS a d - rmid) ^ 2 < R ^ 2 := by
      have : (hbarSS a d - rmid) ^ 2 - R ^ 2 < 0 := neg_of_mul_neg_right hbar_neg hk_pos.le
      linarith
    have hbar_abs : |hbarSS a d - rmid| < R := by
      have := sq_lt_sq.mp hbar_sq
      rwa [abs_of_pos hRpos] at this
    have hbar_bounds := abs_lt.mp hbar_abs
    have hni_pos := hPhi_ni_pos hdpos
    rw [hPhi_eq] at hni_pos
    have hni_sq : R ^ 2 < (hSSNI a d - rmid) ^ 2 := by
      have : 0 < (hSSNI a d - rmid) ^ 2 - R ^ 2 := pos_of_mul_pos_right hni_pos hk_pos.le
      linarith
    have hni_lt := hSSNI_lt_rmid hdpos
    have hni_lt_ssi : hSSNI a d < hSSI a d := by
      rw [hSSI_eq]
      nlinarith only [hni_sq, hni_lt, hRpos]
    exact ⟨hni_lt_ssi, by rw [hSSI_eq]; linarith [hbar_bounds.1], by linarith [hbar_bounds.2]⟩
  -- Deduce non-strict ordering for d ≥ 0
  have hLe_all : hSSNI a d ≤ hSSI a d ∧ hSSI a d ≤ hbarSS a d := by
    rcases eq_or_lt_of_le hd0 with rfl | hdpos
    · -- d = 0: all three equal a / 4
      have h1 : hSSNI a 0 = a / 4 := by unfold hSSNI; ring
      have h2 : hbarSS a 0 = a / 4 := by unfold hbarSS; ring
      have h3 : hSSI a 0 = a / 4 := by
        rw [hSSI_eq, hrmid_def, hR_def]; unfold P1 Q2; norm_num; ring
      rw [h1, h2, h3]; exact ⟨le_rfl, le_rfl⟩
    · have hs := hStrict hdpos
      exact ⟨hs.1.le, hs.2.1.le⟩
  -- Part 7: uniqueness of root below hbarSS for d > 0
  have hP7 : 0 < d → ∀ h, h < hbarSS a d → PiFOC a d h - PiDev a d h = 0 → h = hSSI a d := by
    intro hdpos h hlt hzero
    have hs := hStrict hdpos
    rw [hPhi_eq] at hzero
    have hsq : (h - rmid) ^ 2 - R ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_left hk_pos.ne'
    have hfac : (h - (rmid - R)) * (h - (rmid + R)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [hSSI_eq]; linarith
    · linarith
  -- Part 9: hSSI < h → wbarSS1(w1SSI) < wDev
  have hP9 : ∀ h, hSSI a d < h → wbarSS1 a d h (w1SSI a d h) < wDev a d h := by
    intro h hgt
    have hgt_ni : hSSNI a d < h := lt_of_le_of_lt hLe_all.1 hgt
    -- Express 2 * (12 - d^2) * D d * (wDev - wbarSS1(w1SSI)) as dw_h * (h - hSSNI) + (ni_minus_hw_term)
    set dw_h : ℝ := 2448 * (1 - d) ^ 7 + 13608 * d * (1 - d) ^ 6 + 31452 * d ^ 2 * (1 - d) ^ 5 +
        39258 * d ^ 3 * (1 - d) ^ 4 + 28668 * d ^ 4 * (1 - d) ^ 3 + 12285 * d ^ 5 * (1 - d) ^ 2 +
        2868 * d ^ 6 * (1 - d) + 282 * d ^ 7 with hdwh_def
    set dw_rem : ℝ := d ^ 3 * (1 - d) * (24 * (1 - d) ^ 4 + 76 * d * (1 - d) ^ 3 +
        82 * d ^ 2 * (1 - d) ^ 2 + 37 * d ^ 3 * (1 - d) + 6 * d ^ 4) with hdwrem_def
    have hdwh_pos : 0 < dw_h := by rw [hdwh_def]; positivity
    have hdwrem_nn : 0 ≤ dw_rem := by rw [hdwrem_def]; positivity
    have hId : 2 * (12 - d ^ 2) * D d * (wDev a d h - wbarSS1 a d h (w1SSI a d h)) =
        dw_h * (h - hSSNI a d) + a * dw_rem / (2 - d) ^ 2 := by
      rw [wDev_eq_mid a d h hd0 hd1]
      unfold wbarSS1 w1SSI hSSNI
      rw [hdwh_def, hdwrem_def]
      field_simp [h2md.ne', h12d2.ne', hDpos.ne']
      unfold D; ring
    have hRHS_pos : 0 < dw_h * (h - hSSNI a d) + a * dw_rem / (2 - d) ^ 2 :=
      add_pos_of_pos_of_nonneg (mul_pos hdwh_pos (by linarith)) (by positivity)
    have hLHS_pos : 0 < 2 * (12 - d ^ 2) * D d * (wDev a d h - wbarSS1 a d h (w1SSI a d h)) := by
      linarith
    have hsub_pos : 0 < wDev a d h - wbarSS1 a d h (w1SSI a d h) :=
      pos_of_mul_pos_right hLHS_pos (by positivity)
    linarith
  exact ⟨hP1, hP2, hP3, hP4, hP5, hP6, hP7, hP8, hP9, hLe_all.1, hLe_all.2,
    fun hdpos => ⟨(hStrict hdpos).1, (hStrict hdpos).2.1⟩⟩
