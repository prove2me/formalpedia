-- Prove2me | solution 1 for Teletriage.OneShot.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-10-21T16:30:41.155198+00:00
-- url     : https://prove2.me/submissions/ff27a083-c27c-49c9-af52-6864105f8ed9

import Mathlib
import Definitions.hex_59.hex_30.Def_Teletriage_OneShot_Model
import Theorems.hex_e0.hex_1a.Thm_Teletriage_OneShot_middle_comparisons
import Theorems.hex_66.hex_5c.Thm_Teletriage_OneShot_costTT_outside

namespace Teletriage.OneShot.Dev

open Teletriage.OneShot

variable (P : Params)

theorem b0_facts (hS : P.Standing) :
    0 < b0 P ∧ b0 P < 1 ∧ P.cP = (1 - b0 P) * P.cE ∧ 0 < P.cE := by
  obtain ⟨hp, hpe, -⟩ := hS
  have hE : 0 < P.cE := by linarith
  have hlt : P.cP / P.cE < 1 := (div_lt_one hE).2 hpe
  have hpos : 0 < P.cP / P.cE := div_pos hp hE
  refine ⟨by unfold b0; linarith, by unfold b0; linarith, ?_, hE⟩
  unfold b0; field_simp; ring

theorem k_eq (hS : P.Standing) : P.cT / P.cP * (1 - b0 P) = P.cT / P.cE := by
  obtain ⟨hp, hpe, -⟩ := hS
  have hE : 0 < P.cE := by linarith
  unfold b0; field_simp; ring

theorem cT_eq (hS : P.Standing) : P.cT = P.cT / P.cE * P.cE := by
  have := (b0_facts P hS).2.2.2
  field_simp

/-- products `p * (a / p) = a` when `0 ≤ a ≤ p`. -/
theorem mul_div_self' (p a : ℝ) (ha : 0 ≤ a) (hap : a ≤ p) : p * (a / p) = a := by
  rcases eq_or_lt_of_le (ha.trans hap) with h | h
  · rw [← h]; simp; linarith
  · field_simp

theorem pS_bPS (hS : P.Standing) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    probPS P b * bPS P b = P.α * b := by
  obtain ⟨-, -, -, hα0, hα1, hβ0, hβ1⟩ := hS
  unfold bPS
  apply mul_div_self' _ _ (mul_nonneg hα0 hb0)
  unfold probPS; nlinarith [mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 hb1)]

theorem pC_bPC (hS : P.Standing) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    probPC P b * bPC P b = (1 - P.α) * b := by
  obtain ⟨-, -, -, hα0, hα1, hβ0, hβ1⟩ := hS
  unfold bPC
  apply mul_div_self' _ _ (mul_nonneg (sub_nonneg.2 hα1) hb0)
  unfold probPC; nlinarith [mul_nonneg hβ0 (sub_nonneg.2 hb1)]

theorem pS_nonneg (hS : P.Standing) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ probPS P b := by
  obtain ⟨-, -, -, hα0, hα1, hβ0, hβ1⟩ := hS
  unfold probPS
  nlinarith [mul_nonneg (sub_nonneg.2 hβ1) (sub_nonneg.2 hb1), mul_nonneg hα0 hb0]

theorem pC_nonneg (hS : P.Standing) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ probPC P b := by
  obtain ⟨-, -, -, hα0, hα1, hβ0, hβ1⟩ := hS
  unfold probPC
  nlinarith [mul_nonneg hβ0 (sub_nonneg.2 hb1), mul_nonneg (sub_nonneg.2 hα1) hb0]

theorem pS_add_pC (b : ℝ) : probPS P b + probPC P b = 1 := by
  unfold probPS probPC; ring

/-- The general formula for the teletriage cost. -/
theorem costTT_formula (hS : P.Standing) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    costTT P b = P.cT + min (probPS P b * P.cE) (probPS P b * P.cP + P.α * b * P.cE)
      + min (probPC P b * P.cE) (probPC P b * P.cP + (1 - P.α) * b * P.cE) := by
  unfold costTT V0 costPCP
  rw [mul_min_of_nonneg _ _ (pS_nonneg P hS b hb0 hb1),
    mul_min_of_nonneg _ _ (pC_nonneg P hS b hb0 hb1)]
  have h1 := pS_bPS P hS b hb0 hb1
  have h2 := pC_bPC P hS b hb0 hb1
  congr 2
  · congr 1; rw [mul_add, ← mul_assoc, h1]
  · congr 1; rw [mul_add, ← mul_assoc, h2]

theorem DL_pos (hS : P.Standing) (hI : P.Informative) :
    0 < P.β * b0 P + (1 - P.α) * (1 - b0 P) := by
  obtain ⟨hb0, hb1, -⟩ := b0_facts P hS
  obtain ⟨-, -, -, hα0, hα1, hβ0, hβ1⟩ := hS
  unfold Params.Informative at hI
  nlinarith [mul_pos (show (0:ℝ) < 1 - P.α by linarith) (show (0:ℝ) < 1 - b0 P by linarith),
    mul_nonneg hβ0 hb0.le]

theorem DH_pos (hS : P.Standing) (hI : P.Informative) :
    0 < (1 - P.β) * b0 P + P.α * (1 - b0 P) := by
  obtain ⟨hb0, hb1, -⟩ := b0_facts P hS
  obtain ⟨-, -, -, hα0, hα1, hβ0, hβ1⟩ := hS
  unfold Params.Informative at hI
  nlinarith [mul_pos (show (0:ℝ) < 1 - P.β by linarith) hb0,
    mul_nonneg hα0 (show (0:ℝ) ≤ 1 - b0 P by linarith)]

theorem bLL_mul (hS : P.Standing) (hI : P.Informative) :
    bLowLow P * (P.β * b0 P + (1 - P.α) * (1 - b0 P)) = P.β * b0 P := by
  unfold bLowLow; exact div_mul_cancel₀ _ (DL_pos P hS hI).ne'

theorem bHH_mul (hS : P.Standing) (hI : P.Informative) :
    bHighHigh P * ((1 - P.β) * b0 P + P.α * (1 - b0 P)) = (1 - P.β) * b0 P := by
  unfold bHighHigh; exact div_mul_cancel₀ _ (DH_pos P hS hI).ne'

theorem bL_mul (hS : P.Standing) (hI : P.Informative) :
    bLow P * (P.β * b0 P + (1 - P.α) * (1 - b0 P)) = P.β * b0 P + P.cT / P.cE := by
  unfold bLow; rw [div_mul_cancel₀ _ (DL_pos P hS hI).ne', k_eq P hS]

theorem bH_mul (hS : P.Standing) (hI : P.Informative) :
    bHigh P * ((1 - P.β) * b0 P + P.α * (1 - b0 P)) = (1 - P.β) * b0 P - P.cT / P.cE := by
  unfold bHigh; rw [div_mul_cancel₀ _ (DH_pos P hS hI).ne', k_eq P hS]

theorem k_nonneg (hS : P.Standing) : 0 ≤ P.cT / P.cE :=
  div_nonneg hS.2.2.1 (b0_facts P hS).2.2.2.le

/-- Comparison `x ≤ t` where `t * D = N`, `D > 0`. -/
theorem le_of_mul {x t D N : ℝ} (hD : 0 < D) (ht : t * D = N) : x ≤ t ↔ x * D ≤ N := by
  rw [← ht]; exact (mul_le_mul_iff_of_pos_right hD).symm

theorem lt_of_mul {x t D N : ℝ} (hD : 0 < D) (ht : t * D = N) : x < t ↔ x * D < N := by
  rw [← ht]; exact (mul_lt_mul_iff_of_pos_right hD).symm

theorem ge_of_mul {x t D N : ℝ} (hD : 0 < D) (ht : t * D = N) : t ≤ x ↔ N ≤ x * D := by
  rw [← ht]; exact (mul_le_mul_iff_of_pos_right hD).symm

theorem gt_of_mul {x t D N : ℝ} (hD : 0 < D) (ht : t * D = N) : t < x ↔ N < x * D := by
  rw [← ht]; exact (mul_lt_mul_iff_of_pos_right hD).symm

/-- Ordering of thresholds. -/
theorem thresholds (hS : P.Standing) (hI : P.Informative) :
    bLowLow P ≤ bLow P ∧ bHigh P ≤ bHighHigh P ∧ bLowLow P ≤ b0 P ∧ b0 P ≤ bHighHigh P ∧
    0 ≤ bLowLow P ∧ bHighHigh P ≤ 1 ∧ 0 < bHighHigh P ∧ bLowLow P < 1 := by
  have hDL := DL_pos P hS hI
  have hDH := DH_pos P hS hI
  have hk := k_nonneg P hS
  obtain ⟨hb0, hb1, -⟩ := b0_facts P hS
  have e1 := bLL_mul P hS hI
  have e2 := bHH_mul P hS hI
  have e3 := bL_mul P hS hI
  have e4 := bH_mul P hS hI
  obtain ⟨-, -, -, hα0, hα1, hβ0, hβ1⟩ := hS
  unfold Params.Informative at hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (ge_of_mul hDL e1).2 (by rw [e3]; linarith)
  · exact (le_of_mul hDH e2).2 (by rw [e4]; linarith)
  · refine (ge_of_mul hDL e1).2 ?_
    nlinarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 - P.α - P.β by linarith) hb0.le)
      (show (0:ℝ) ≤ 1 - b0 P by linarith)]
  · refine (le_of_mul hDH e2).2 ?_
    nlinarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 1 - P.α - P.β by linarith) hb0.le)
      (show (0:ℝ) ≤ 1 - b0 P by linarith)]
  · unfold bLowLow; exact div_nonneg (mul_nonneg hβ0 hb0.le) hDL.le
  · refine (ge_of_mul hDH e2).2 ?_
    nlinarith [mul_nonneg hα0 (show (0:ℝ) ≤ 1 - b0 P by linarith)]
  · unfold bHighHigh; exact div_pos (mul_pos (by linarith) hb0) hDH
  · refine (gt_of_mul hDL e1).2 ?_
    nlinarith [mul_pos (show (0:ℝ) < 1 - P.α by linarith) (show (0:ℝ) < 1 - b0 P by linarith)]

theorem ED_iff (hS : P.Standing) (x : ℝ) : P.cE ≤ costPCP P x ↔ b0 P ≤ x := by
  obtain ⟨-, -, hcP, hE⟩ := b0_facts P hS
  unfold costPCP; rw [hcP]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem piED_eq (hS : P.Standing) (x : ℝ) : piED P x = if b0 P ≤ x then 1 else x := by
  unfold piED actNoTT
  by_cases h : b0 P ≤ x
  · rw [if_pos ((ED_iff P hS x).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((ED_iff P hS x).1 h')), if_neg h]

theorem piDD_eq (hS : P.Standing) (x : ℝ) : piDD P x = if b0 P ≤ x then 0 else x := by
  unfold piDD actNoTT
  by_cases h : b0 P ≤ x
  · rw [if_pos ((ED_iff P hS x).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((ED_iff P hS x).1 h')), if_neg h]

theorem idS (hS : P.Standing) (b : ℝ) :
    b0 P * probPS P b - P.α * b = (1 - P.β) * b0 P - b * ((1 - P.β) * b0 P + P.α * (1 - b0 P)) := by
  unfold probPS; ring

theorem idC (hS : P.Standing) (b : ℝ) :
    b0 P * probPC P b - (1 - P.α) * b = P.β * b0 P - b * (P.β * b0 P + (1 - P.α) * (1 - b0 P)) := by
  unfold probPC; ring

theorem bPS_lt_iff (hS : P.Standing) (hI : P.Informative) (b : ℝ) (hp : 0 < probPS P b) :
    bPS P b < b0 P ↔ b < bHighHigh P := by
  unfold bPS
  rw [div_lt_iff₀ hp, lt_of_mul (DH_pos P hS hI) (bHH_mul P hS hI)]
  have := idS P hS b
  constructor <;> intro h <;> nlinarith

theorem bPS_le_iff (hS : P.Standing) (hI : P.Informative) (b : ℝ) (hp : 0 < probPS P b) :
    bPS P b ≤ b0 P ↔ b ≤ bHighHigh P := by
  unfold bPS
  rw [div_le_iff₀ hp, le_of_mul (DH_pos P hS hI) (bHH_mul P hS hI)]
  have := idS P hS b
  constructor <;> intro h <;> nlinarith

theorem bPC_lt_iff (hS : P.Standing) (hI : P.Informative) (b : ℝ) (hp : 0 < probPC P b) :
    bPC P b < b0 P ↔ b < bLowLow P := by
  unfold bPC
  rw [div_lt_iff₀ hp, lt_of_mul (DL_pos P hS hI) (bLL_mul P hS hI)]
  have := idC P hS b
  constructor <;> intro h <;> nlinarith

theorem bPC_le_iff (hS : P.Standing) (hI : P.Informative) (b : ℝ) (hp : 0 < probPC P b) :
    bPC P b ≤ b0 P ↔ b ≤ bLowLow P := by
  unfold bPC
  rw [div_le_iff₀ hp, le_of_mul (DL_pos P hS hI) (bLL_mul P hS hI)]
  have := idC P hS b
  constructor <;> intro h <;> nlinarith

theorem pS_pos (hS : P.Standing) (hI : P.Informative) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    0 < probPS P b := by
  obtain ⟨-, -, -, hα0, hα1, hβ0, hβ1⟩ := hS
  unfold Params.Informative at hI
  unfold probPS
  nlinarith [mul_pos (show (0:ℝ) < 1 - P.β by linarith) (show (0:ℝ) < 1 - b by linarith),
    mul_nonneg hα0 hb0]

theorem pC_pos (hS : P.Standing) (hI : P.Informative) (b : ℝ) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    0 < probPC P b := by
  obtain ⟨-, -, -, hα0, hα1, hβ0, hβ1⟩ := hS
  unfold Params.Informative at hI
  unfold probPC
  nlinarith [mul_pos (show (0:ℝ) < 1 - P.α by linarith) hb0,
    mul_nonneg hβ0 (show (0:ℝ) ≤ 1 - b by linarith)]

theorem idM1 (hS : P.Standing) (b : ℝ) :
    probPS P b * P.cE - (probPS P b * P.cP + P.α * b * P.cE) =
      P.cE * ((1 - P.β) * b0 P - b * ((1 - P.β) * b0 P + P.α * (1 - b0 P))) := by
  rw [(b0_facts P hS).2.2.1]; unfold probPS; ring

theorem idM2 (hS : P.Standing) (b : ℝ) :
    probPC P b * P.cE - (probPC P b * P.cP + (1 - P.α) * b * P.cE) =
      P.cE * (P.β * b0 P - b * (P.β * b0 P + (1 - P.α) * (1 - b0 P))) := by
  rw [(b0_facts P hS).2.2.1]; unfold probPC; ring

theorem costTT_high (hS : P.Standing) (hI : P.Informative) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h : bHighHigh P ≤ b) : costTT P b = P.cT + P.cE := by
  have th := thresholds P hS hI
  have hE := (b0_facts P hS).2.2.2
  have h1 := (ge_of_mul (DH_pos P hS hI) (bHH_mul P hS hI)).1 h
  obtain ⟨-, -, t3, t4, -⟩ := th
  have h2 := (ge_of_mul (x := b) (DL_pos P hS hI) (bLL_mul P hS hI)).1 (by linarith)
  have m1 := idM1 P hS b
  have m2 := idM2 P hS b
  rw [costTT_formula P hS b hb0 hb1, min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
  have := pS_add_pC P b
  linear_combination P.cE * this

theorem costTT_low (hS : P.Standing) (hI : P.Informative) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (h : b ≤ bLowLow P) : costTT P b = P.cT + costPCP P b := by
  have th := thresholds P hS hI
  have hE := (b0_facts P hS).2.2.2
  obtain ⟨-, -, t3, t4, -⟩ := th
  have h1 := (le_of_mul (x := b) (DH_pos P hS hI) (bHH_mul P hS hI)).1 (by linarith)
  have h2 := (le_of_mul (DL_pos P hS hI) (bLL_mul P hS hI)).1 h
  have m1 := idM1 P hS b
  have m2 := idM2 P hS b
  rw [costTT_formula P hS b hb0 hb1, min_eq_right (by nlinarith), min_eq_right (by nlinarith)]
  have := pS_add_pC P b
  unfold costPCP
  linear_combination P.cP * this

theorem costTT_mid (hS : P.Standing) (hI : P.Informative) (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hlo : bLowLow P ≤ b) (hhi : b ≤ bHighHigh P) :
    costTT P b - P.cE = P.cE * (b * ((1 - P.β) * b0 P + P.α * (1 - b0 P)) -
      ((1 - P.β) * b0 P - P.cT / P.cE)) ∧
    costTT P b - costPCP P b = P.cE * ((P.β * b0 P + P.cT / P.cE) -
      b * (P.β * b0 P + (1 - P.α) * (1 - b0 P))) := by
  have hE := (b0_facts P hS).2.2.2
  have hcP := (b0_facts P hS).2.2.1
  have hcT := cT_eq P hS
  have h1 := (le_of_mul (DH_pos P hS hI) (bHH_mul P hS hI)).1 hhi
  have h2 := (ge_of_mul (DL_pos P hS hI) (bLL_mul P hS hI)).1 hlo
  have m1 := idM1 P hS b
  have m2 := idM2 P hS b
  rw [costTT_formula P hS b hb0 hb1, min_eq_right (by nlinarith), min_eq_left (by nlinarith)]
  unfold costPCP
  rw [hcP]; rw [hcP] at m1 m2
  have hs := pS_add_pC P b
  constructor
  · unfold probPS at *; unfold probPC at *; linear_combination hcT
  · unfold probPS at *; unfold probPC at *; linear_combination hcT

theorem crossing (hS : P.Standing) (hI : P.Informative) :
    (bLow P < b0 P ↔ 0 < (1 - P.α - P.β) * b0 P * (1 - b0 P) - P.cT / P.cE) ∧
    (b0 P < bHigh P ↔ 0 < (1 - P.α - P.β) * b0 P * (1 - b0 P) - P.cT / P.cE) := by
  rw [gt_of_mul (DL_pos P hS hI) (bL_mul P hS hI), lt_of_mul (DH_pos P hS hI) (bH_mul P hS hI)]
  constructor <;> constructor <;> intro h <;> nlinarith

theorem mid_cmp (hS : P.Standing) (hI : P.Informative) (b : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hlo : bLowLow P ≤ b) (hhi : b ≤ bHighHigh P) :
    (costTT P b < P.cE ↔ b < bHigh P) ∧ (costTT P b < costPCP P b ↔ bLow P < b) ∧
    (P.cE ≤ costTT P b ↔ bHigh P ≤ b) ∧ (costTT P b ≤ costPCP P b ↔ bLow P ≤ b) := by
  obtain ⟨e1, e2⟩ := costTT_mid P hS hI b hb0 hb1 hlo hhi
  have hE := (b0_facts P hS).2.2.2
  rw [lt_of_mul (DH_pos P hS hI) (bH_mul P hS hI), gt_of_mul (DL_pos P hS hI) (bL_mul P hS hI),
    ge_of_mul (DH_pos P hS hI) (bH_mul P hS hI), ge_of_mul (DL_pos P hS hI) (bL_mul P hS hI)]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩⟩
  all_goals first
    | nlinarith
    | (by_contra hc; push_neg at hc; nlinarith)

theorem actTT_TT (b : ℝ) (h1 : costTT P b < P.cE) (h2 : costTT P b ≤ costPCP P b) :
    actTT P b = .TT := by
  unfold actTT
  rw [if_neg (fun h => absurd h.2 (not_le.2 h1)), if_pos h2]

theorem actTT_ED (b : ℝ) (h1 : P.cE ≤ costPCP P b) (h2 : P.cE ≤ costTT P b) :
    actTT P b = .ED := by
  unfold actTT; rw [if_pos ⟨h1, h2⟩]

theorem m_proposition_2 (P : Params) (hS : P.Standing) (hI : P.Informative) (b : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (bLow P < bHigh P →
      (b < bLow P → costPCP P b < P.cE ∧ costPCP P b ≤ costTT P b) ∧
      (bLow P < b → b < bHigh P →
        actTT P b = .TT ∧ costTT P b < P.cE ∧ costTT P b < costPCP P b) ∧
      (bHigh P ≤ b → actTT P b = .ED)) ∧
    (bHigh P ≤ bLow P →
      min P.cE (costPCP P b) ≤ costTT P b ∧ actTT P b ≠ .TT) := by
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ := thresholds P hS hI
  obtain ⟨c1, c2⟩ := crossing P hS hI
  have hT := hS.2.2.1
  have hk := k_nonneg P hS
  have hE := (b0_facts P hS).2.2.2
  constructor
  · intro hlh
    have hQ : 0 < (1 - P.α - P.β) * b0 P * (1 - b0 P) - P.cT / P.cE := by
      by_contra hc
      have := mt c1.1 hc; have := mt c2.1 hc; push_neg at *; linarith
    have hl0 := c1.2 hQ
    have hh0 := c2.2 hQ
    refine ⟨fun h => ?_, fun h h' => ?_, fun h => ?_⟩
    · have hlt : costPCP P b < P.cE := not_le.1 (fun h' => by
        have := (ED_iff P hS b).1 h'; linarith)
      refine ⟨hlt, ?_⟩
      by_cases hL : b ≤ bLowLow P
      · rw [(Teletriage.OneShot.costTT_outside P hS hI b hb0 hb1).2 hL]; linarith
      · have := (mid_cmp P hS hI b hb0 hb1 (le_of_lt (not_le.1 hL)) (by linarith)).2.2.2
        by_contra hc; push_neg at hc; linarith [this.1 hc.le]
    · have m := Teletriage.OneShot.middle_comparisons P hS hI b hb0 hb1 (by linarith) (by linarith)
      have a1 := m.1.2 h'
      have a2 := m.2.2 h
      exact ⟨actTT_TT P b a1 a2.le, a1, a2⟩
    · apply actTT_ED P b ((ED_iff P hS b).2 (by linarith))
      by_cases hH : bHighHigh P ≤ b
      · rw [(Teletriage.OneShot.costTT_outside P hS hI b hb0 hb1).1 hH]; linarith
      · exact (mid_cmp P hS hI b hb0 hb1 (by linarith) (le_of_lt (not_le.1 hH))).2.2.1.2 h
  · intro hhl
    have hQ : ¬ (0 < (1 - P.α - P.β) * b0 P * (1 - b0 P) - P.cT / P.cE) := by
      intro hQ; have := c1.2 hQ; have := c2.2 hQ; linarith
    have hl0 : b0 P ≤ bLow P := not_lt.1 (mt c1.1 hQ)
    have hh0 : bHigh P ≤ b0 P := not_lt.1 (mt c2.1 hQ)
    have hkpos : 0 < P.cT / P.cE := by
      have hb := b0_facts P hS
      unfold Params.Informative at hI
      have : 0 < (1 - P.α - P.β) * b0 P * (1 - b0 P) :=
        mul_pos (mul_pos (by linarith) hb.1) (by linarith [hb.2.1])
      linarith
    have hTpos : 0 < P.cT := by
      by_contra hc; have : P.cT = 0 := by linarith
      rw [this, zero_div] at hkpos; exact lt_irrefl _ hkpos
    by_cases hL : b ≤ bLowLow P
    · have e := (Teletriage.OneShot.costTT_outside P hS hI b hb0 hb1).2 hL
      refine ⟨by rw [e]; exact (min_le_right _ _).trans (by linarith), ?_⟩
      unfold actTT
      split_ifs with h1 h2
      · simp
      · rw [e] at h2; linarith
      · simp
    by_cases hH : bHighHigh P ≤ b
    · have e := (Teletriage.OneShot.costTT_outside P hS hI b hb0 hb1).1 hH
      refine ⟨by rw [e]; exact (min_le_left _ _).trans (by linarith), ?_⟩
      have := (ED_iff P hS b).2 (by linarith)
      rw [actTT_ED P b this (by rw [e]; linarith)]; simp
    have m := mid_cmp P hS hI b hb0 hb1 (le_of_lt (not_le.1 hL)) (le_of_lt (not_le.1 hH))
    by_cases hb : b0 P ≤ b
    · have a1 := (ED_iff P hS b).2 hb
      have a2 := m.2.2.1.2 (by linarith)
      refine ⟨(min_le_left _ _).trans a2, ?_⟩
      rw [actTT_ED P b a1 a2]; simp
    · push_neg at hb
      have a2 : ¬ costTT P b ≤ costPCP P b := fun h => by linarith [m.2.2.2.1 h]
      refine ⟨(min_le_right _ _).trans (le_of_lt (not_le.1 a2)), ?_⟩
      have hc1 : ¬ (P.cE ≤ costPCP P b ∧ P.cE ≤ costTT P b) := fun h => by
        have := (ED_iff P hS b).1 h.1; linarith
      unfold actTT; rw [if_neg hc1, if_neg a2]; simp


end Teletriage.OneShot.Dev

open Teletriage.OneShot

theorem solution (P : Params) (hS : P.Standing) (hI : P.Informative) (b : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (bLow P < bHigh P →
      (b < bLow P → costPCP P b < P.cE ∧ costPCP P b ≤ costTT P b) ∧
      (bLow P < b → b < bHigh P →
        actTT P b = .TT ∧ costTT P b < P.cE ∧ costTT P b < costPCP P b) ∧
      (bHigh P ≤ b → actTT P b = .ED)) ∧
    (bHigh P ≤ bLow P →
      min P.cE (costPCP P b) ≤ costTT P b ∧ actTT P b ≠ .TT) :=
  Teletriage.OneShot.Dev.m_proposition_2 P hS hI b hb0 hb1
