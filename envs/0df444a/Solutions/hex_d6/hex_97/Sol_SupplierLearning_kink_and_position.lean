-- Prove2me | solution 1 for SupplierLearning.kink_and_position
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T19:36:58.52787+00:00
-- url     : https://prove2.me/submissions/41a2b39a-d180-480e-adc1-b1bed127b0e9

import Definitions.hex_a4.hex_1e.Def_SupplierLearning_Params
import Definitions.hex_db.hex_52.Def_SupplierLearning_Params_Standing
import Definitions.hex_1a.hex_ba.Def_SupplierLearning_Params_slopeRight
import Definitions.hex_03.hex_50.Def_SupplierLearning_Params_slopeGap
import Definitions.hex_72.hex_04.Def_SupplierLearning_Params_Candidate
import Definitions.hex_3a.hex_f6.Def_SupplierLearning_Params_SecondOrder
import Definitions.hex_ed.hex_55.Def_SupplierLearning_Params_periodTwoHigh
import Definitions.hex_b3.hex_db.Def_SupplierLearning_Params_periodTwoLow
import Definitions.hex_1d.hex_3f.Def_SupplierLearning_Params_reducedValue
import Definitions.hex_8a.hex_d8.Def_SupplierLearning_Params_kinkPoint
import Definitions.hex_4c.hex_8f.Def_SupplierLearning_Params_capacityDomain
import Theorems.hex_17.hex_c8.Thm_SupplierLearning_reduced_value_concave

open SupplierLearning

namespace KinkAndPositionProof

private lemma one_sub_nu_pos {P : Params} (hP : P.Standing) : 0 < 1 - P.ν := by
  linarith [hP.ν_lt_one]

private lemma one_sub_rho_pos {P : Params} (hP : P.Standing) : 0 < 1 - P.ρ := by
  linarith [hP.ρ_lt_one]

private lemma kappa_pos {P : Params} (hP : P.Standing) : 0 < P.kappa :=
  div_pos hP.ν_pos (one_sub_nu_pos hP)

private lemma deltaC_pos {P : Params} (hP : P.Standing) : 0 < P.deltaC := by
  unfold Params.deltaC; linarith [hP.cost_lt]

private lemma kinkPoint_pos {P : Params} (hP : P.Standing) : 0 < P.kinkPoint :=
  div_pos (deltaC_pos hP) hP.rh_pos

private lemma kinkPoint_mem_capacityDomain {P : Params} (hP : P.Standing) :
    P.kinkPoint ∈ P.capacityDomain := by
  refine ⟨le_of_lt (kinkPoint_pos hP), ?_⟩
  unfold Params.kinkPoint Params.deltaC
  have hrh : P.rh ≠ 0 := ne_of_gt hP.rh_pos
  have heq : (P.rh - P.rl) * ((P.ch - P.cl) / P.rh) =
      (P.ch - P.cl) - (P.rl / P.rh) * (P.ch - P.cl) := by
    field_simp [hrh]
  rw [heq]
  have hpos : 0 < (P.rl / P.rh) * (P.ch - P.cl) :=
    mul_pos (div_pos hP.rl_pos hP.rh_pos) (by linarith [hP.cost_lt])
  linarith

private lemma rh_sub_kappa_deltaR {P : Params} (hP : P.Standing) :
    P.rh - P.kappa * P.deltaR = P.B := by
  unfold Params.kappa Params.deltaR Params.B
  have h1 : 1 - P.ν ≠ 0 := ne_of_gt (one_sub_nu_pos hP)
  field_simp [h1]; ring

private lemma rho_Bprime_sub {P : Params} (hP : P.Standing) :
    P.ρ * P.Bprime - (1 - P.ρ) * P.kappa * P.rh = P.ρ * P.B := by
  unfold Params.Bprime Params.kappa Params.B
  have h1 : 1 - P.ν ≠ 0 := ne_of_gt (one_sub_nu_pos hP)
  have h2 : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
  field_simp [h1, h2]; ring

private lemma Bprime_add_kappa_rh {P : Params} (hP : P.Standing) :
    P.Bprime + P.kappa * P.rh = P.B + P.kappa * P.rh / P.ρ := by
  unfold Params.Bprime Params.kappa Params.B
  have h1 : 1 - P.ν ≠ 0 := ne_of_gt (one_sub_nu_pos hP)
  have h2 : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
  field_simp [h1, h2]; ring

private lemma B_pos_iff {P : Params} (hP : P.Standing) :
    0 < P.B ↔ P.ν * P.rl < P.rh := by
  unfold Params.B
  rw [div_pos_iff_of_pos_right (one_sub_nu_pos hP)]
  constructor <;> intro h <;> linarith

private lemma B_nonpos_iff {P : Params} (hP : P.Standing) :
    P.B ≤ 0 ↔ P.rh ≤ P.ν * P.rl := by
  unfold Params.B
  rw [div_nonpos_iff]
  have h1 := one_sub_nu_pos hP
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  · intro h; right; exact ⟨by linarith, le_of_lt h1⟩

private lemma kink_le_iff {P : Params} (hP : P.Standing) (q : ℝ) :
    P.ch - P.rh * q ≤ P.cl ↔ P.kinkPoint ≤ q := by
  unfold Params.kinkPoint Params.deltaC
  rw [div_le_iff₀ hP.rh_pos]
  constructor <;> intro h <;> linarith

private lemma poolingThreshold_bounds {P : Params} (hP : P.Standing) (hB : P.ν * P.rl < P.rh) :
    0 < P.poolingThreshold ∧ P.poolingThreshold < P.kinkPoint := by
  have hBp : 0 < P.B := (B_pos_iff hP).2 hB
  have hκ : 0 < P.kappa := kappa_pos hP
  have hΔ : 0 < P.deltaC := deltaC_pos hP
  have hsum : 0 < P.Bprime + P.kappa * P.rh := by
    rw [Bprime_add_kappa_rh hP]
    exact add_pos hBp (div_pos (mul_pos hκ hP.rh_pos) hP.ρ_pos)
  unfold Params.poolingThreshold Params.kinkPoint
  constructor
  · exact div_pos (mul_pos hκ hΔ) (mul_pos hP.ρ_pos hsum)
  · rw [div_lt_div_iff₀ (mul_pos hP.ρ_pos hsum) hP.rh_pos, Bprime_add_kappa_rh hP]
    have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
    have hEq : P.deltaC * (P.ρ * (P.B + P.kappa * P.rh / P.ρ)) - P.kappa * P.deltaC * P.rh =
        P.deltaC * P.ρ * P.B := by field_simp [hρ]; ring
    have hpos : 0 < P.deltaC * P.ρ * P.B := mul_pos (mul_pos hΔ hP.ρ_pos) hBp
    linarith

private noncomputable def yPool (P : Params) (q : ℝ) : ℝ := P.poolingQuantity q

private noncomputable def ySgl (P : Params) (q : ℝ) : ℝ :=
  (P.a₂ - P.ch + P.rh * q) / 2 - 1 / 2 * P.kappa * P.deltaC - 1 / 2 * P.kappa * q * P.deltaR

private noncomputable def zSgl (P : Params) : ℝ :=
  (P.a₂ - P.ch) / 2 - 1 / 2 * P.kappa * P.deltaC

private noncomputable def yDbl (P : Params) (q : ℝ) : ℝ :=
  (P.a₂ - P.ch + P.rh * q) / 2 + 1 / 2 * P.kappa * ((P.rh - P.ρ * P.rl) / P.ρ) * q -
    1 / 2 * P.kappa * (1 / P.ρ) * P.deltaC

private noncomputable def zDbl (P : Params) (q : ℝ) : ℝ :=
  (P.a₂ - P.ch) / 2 - 1 / 2 * P.kappa * P.rh * q

private noncomputable def FPool (P : Params) (q : ℝ) : ℝ :=
  (P.a₁ - P.ch - P.kappa * P.deltaC) * q - q ^ 2 + P.δ * (yPool P q) ^ 2

private noncomputable def FSgl (P : Params) (q : ℝ) : ℝ :=
  (P.a₁ - P.ch - P.kappa * P.deltaC) * q - q ^ 2 +
    P.δ * P.ρ * (ySgl P q) ^ 2 + P.δ * (1 - P.ρ) * (zSgl P) ^ 2

private noncomputable def FDbl (P : Params) (q : ℝ) : ℝ :=
  (P.a₁ - P.ch - P.kappa * P.deltaC) * q - q ^ 2 +
    P.δ * P.ρ * (yDbl P q) ^ 2 + P.δ * (1 - P.ρ) * (zDbl P q) ^ 2

private lemma yPool_eq (P : Params) (hP : P.Standing) (q : ℝ) :
    yPool P q = (P.a₂ - P.ch - P.kappa * P.deltaC) / 2 + (P.ρ * P.B / 2) * q := by
  unfold yPool Params.poolingQuantity
  rw [← rh_sub_kappa_deltaR hP]; ring

private lemma ySgl_eq (P : Params) (hP : P.Standing) (q : ℝ) :
    ySgl P q = zSgl P + (P.B / 2) * q := by
  unfold ySgl zSgl
  rw [← rh_sub_kappa_deltaR hP]; ring

private lemma yDbl_eq (P : Params) (q : ℝ) :
    yDbl P q = (P.a₂ - P.ch - P.kappa * P.deltaC / P.ρ) / 2 + (P.Bprime / 2) * q := by
  unfold yDbl Params.Bprime; ring

private lemma yDbl_sub_zDbl (P : Params) (hP : P.Standing) (q : ℝ) :
    yDbl P q - zDbl P q =
      (P.ρ * (P.Bprime + P.kappa * P.rh) * q - P.kappa * P.deltaC) / (2 * P.ρ) := by
  unfold yDbl zDbl Params.Bprime
  have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
  field_simp [hρ]; ring

private lemma yPool_eq_convex_dbl (P : Params) (hP : P.Standing) (q : ℝ) :
    yPool P q = P.ρ * yDbl P q + (1 - P.ρ) * zDbl P q := by
  rw [yPool_eq P hP, yDbl_eq]; unfold zDbl
  have h := rho_Bprime_sub hP
  have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
  field_simp [hρ]
  linear_combination -q * h

private lemma slopeRight_eq (P : Params) (hP : P.Standing) (q y : ℝ) :
    P.slopeRight q y = P.a₁ - P.ch - P.kappa * P.deltaC - 2 * q + P.δ * P.ρ * P.B * y := by
  unfold Params.slopeRight
  rw [← rh_sub_kappa_deltaR hP]; ring

private lemma slopeRight_add_gap_eq (P : Params) (hP : P.Standing) (q y z : ℝ) :
    P.slopeRight q y + P.slopeGap y z = P.a₁ - P.ch - P.kappa * P.deltaC - 2 * q +
      P.δ * P.ρ * P.Bprime * y - P.δ * (1 - P.ρ) * P.kappa * P.rh * z := by
  rw [slopeRight_eq P hP]
  unfold Params.slopeGap
  linear_combination -P.δ * y * rho_Bprime_sub hP

private lemma hasDerivAt_affine (c k q : ℝ) :
    HasDerivAt (fun x : ℝ => c + k * x) k q := by
  have h : HasDerivAt (fun x : ℝ => c + k * x) (0 + k * 1) q :=
    (hasDerivAt_const q c).add ((hasDerivAt_id q).const_mul k)
  simpa only [zero_add, mul_one] using h

private lemma hasDerivAt_affine_sub (c k q : ℝ) :
    HasDerivAt (fun x : ℝ => c - k * x) (-k) q := by
  have h : HasDerivAt (fun x : ℝ => c - k * x) (0 - k * 1) q :=
    (hasDerivAt_const q c).sub ((hasDerivAt_id q).const_mul k)
  simpa only [zero_sub, mul_one] using h

private lemma hasDerivAt_FPool (P : Params) (hP : P.Standing) (q : ℝ) :
    HasDerivAt (FPool P) (P.slopeRight q (yPool P q)) q := by
  have hy : HasDerivAt (yPool P) (P.ρ * P.B / 2) q := by
    have hfun : yPool P = fun x => (P.a₂ - P.ch - P.kappa * P.deltaC) / 2 + (P.ρ * P.B / 2) * x :=
      funext (yPool_eq P hP)
    rw [hfun]
    exact hasDerivAt_affine _ _ q
  have hF : HasDerivAt (FPool P) ((P.a₁ - P.ch - P.kappa * P.deltaC) * 1 - 2 * q ^ 1 +
      P.δ * (2 * (yPool P q) ^ 1 * (P.ρ * P.B / 2))) q := by
    unfold FPool
    exact (((hasDerivAt_id q).const_mul _).sub (hasDerivAt_pow 2 q)).add
      ((hy.pow 2).const_mul P.δ)
  convert hF using 1
  rw [slopeRight_eq P hP]; ring

private lemma hasDerivAt_FSgl (P : Params) (hP : P.Standing) (q : ℝ) :
    HasDerivAt (FSgl P) (P.slopeRight q (ySgl P q)) q := by
  have hy : HasDerivAt (ySgl P) (P.B / 2) q := by
    have hfun : ySgl P = fun x => zSgl P + (P.B / 2) * x := funext (ySgl_eq P hP)
    rw [hfun]
    exact hasDerivAt_affine _ _ q
  have hF : HasDerivAt (FSgl P) ((P.a₁ - P.ch - P.kappa * P.deltaC) * 1 - 2 * q ^ 1 +
      P.δ * P.ρ * (2 * (ySgl P q) ^ 1 * (P.B / 2)) + 0) q := by
    unfold FSgl
    exact ((((hasDerivAt_id q).const_mul _).sub (hasDerivAt_pow 2 q)).add
      ((hy.pow 2).const_mul (P.δ * P.ρ))).add (hasDerivAt_const q _)
  convert hF using 1
  rw [slopeRight_eq P hP]; ring

private lemma hasDerivAt_FDbl (P : Params) (hP : P.Standing) (q : ℝ) :
    HasDerivAt (FDbl P) (P.slopeRight q (yDbl P q) + P.slopeGap (yDbl P q) (zDbl P q)) q := by
  have hy : HasDerivAt (yDbl P) (P.Bprime / 2) q := by
    have hfun : yDbl P = fun x => (P.a₂ - P.ch - P.kappa * P.deltaC / P.ρ) / 2 + (P.Bprime / 2) * x :=
      funext (yDbl_eq P)
    rw [hfun]
    exact hasDerivAt_affine _ _ q
  have hz : HasDerivAt (zDbl P) (-(1 / 2 * P.kappa * P.rh)) q := by
    unfold zDbl
    exact hasDerivAt_affine_sub _ _ q
  have hF : HasDerivAt (FDbl P) ((P.a₁ - P.ch - P.kappa * P.deltaC) * 1 - 2 * q ^ 1 +
      P.δ * P.ρ * (2 * (yDbl P q) ^ 1 * (P.Bprime / 2)) +
      P.δ * (1 - P.ρ) * (2 * (zDbl P q) ^ 1 * (-(1 / 2 * P.kappa * P.rh)))) q := by
    unfold FDbl
    exact ((((hasDerivAt_id q).const_mul _).sub (hasDerivAt_pow 2 q)).add
      ((hy.pow 2).const_mul (P.δ * P.ρ))).add ((hz.pow 2).const_mul (P.δ * (1 - P.ρ)))
  convert hF using 1
  rw [slopeRight_add_gap_eq P hP]; ring

private lemma reducedObjective_pool (P : Params) (hP : P.Standing) (q : ℝ) :
    P.reducedObjective q (yPool P q) (yPool P q) = FPool P q := by
  unfold Params.reducedObjective Params.typeSurplus Params.rentBound Params.rentFloor
    Params.cost Params.rate FPool
  dsimp only
  have hmax : max (0 : ℝ) ((P.deltaC - P.rh * q) * (yPool P q - yPool P q)) = 0 := by simp
  rw [hmax]
  linear_combination -2 * P.δ * yPool P q * yPool_eq P hP q +
    P.δ * P.ρ * q * yPool P q * rh_sub_kappa_deltaR hP

private lemma reducedObjective_sgl (P : Params) (hP : P.Standing) {q : ℝ}
    (hk : P.kinkPoint ≤ q) (hzy : zSgl P ≤ ySgl P q) :
    P.reducedObjective q (ySgl P q) (zSgl P) = FSgl P q := by
  unfold Params.reducedObjective Params.typeSurplus Params.rentBound Params.rentFloor
    Params.cost Params.rate FSgl
  dsimp only
  have hle : P.deltaC - P.rh * q ≤ 0 := by
    have := (kink_le_iff hP q).2 hk
    unfold Params.deltaC; linarith
  have hmax : max (0 : ℝ) ((P.deltaC - P.rh * q) * (ySgl P q - zSgl P)) = 0 :=
    max_eq_left (mul_nonpos_of_nonpos_of_nonneg hle (sub_nonneg.2 hzy))
  rw [hmax]
  have hy := ySgl_eq P hP q
  have hB := rh_sub_kappa_deltaR hP
  unfold zSgl at hy ⊢
  linear_combination -2 * P.δ * P.ρ * ySgl P q * hy + P.δ * P.ρ * q * ySgl P q * hB

private lemma reducedObjective_dbl (P : Params) (hP : P.Standing) {q : ℝ}
    (hk : q ≤ P.kinkPoint) (hzy : zDbl P q ≤ yDbl P q) :
    P.reducedObjective q (yDbl P q) (zDbl P q) = FDbl P q := by
  unfold Params.reducedObjective Params.typeSurplus Params.rentBound Params.rentFloor
    Params.cost Params.rate FDbl
  dsimp only
  have hge : 0 ≤ P.deltaC - P.rh * q := by
    unfold Params.kinkPoint at hk
    have := (le_div_iff₀ hP.rh_pos).1 hk
    linarith
  have hmax : max (0 : ℝ) ((P.deltaC - P.rh * q) * (yDbl P q - zDbl P q)) =
      (P.deltaC - P.rh * q) * (yDbl P q - zDbl P q) :=
    max_eq_right (mul_nonneg hge (sub_nonneg.2 hzy))
  rw [hmax]
  have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
  have hy := yDbl_eq P q
  have hrel := rho_Bprime_sub hP
  have hB := rh_sub_kappa_deltaR hP
  have hkey : P.ρ * (P.a₂ - P.ch + P.rh * q - P.kappa * (P.deltaC + P.deltaR * q)) -
      P.kappa * (1 - P.ρ) * (P.deltaC - P.rh * q) = 2 * P.ρ * yDbl P q := by
    rw [hy]; field_simp [hρ]
    linear_combination q * P.ρ * hB - q * hrel
  unfold zDbl
  linear_combination P.δ * yDbl P q * hkey

private lemma ySgl_eq_yDbl_at_kink (P : Params) (hP : P.Standing) :
    ySgl P P.kinkPoint = yDbl P P.kinkPoint := by
  unfold ySgl yDbl Params.kinkPoint Params.deltaR
  have hrh : P.rh ≠ 0 := ne_of_gt hP.rh_pos
  have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
  field_simp [hrh, hρ]; ring

private lemma zSgl_eq_zDbl_at_kink (P : Params) (hP : P.Standing) :
    zSgl P = zDbl P P.kinkPoint := by
  unfold zSgl zDbl Params.kinkPoint
  have hrh : P.rh ≠ 0 := ne_of_gt hP.rh_pos
  field_simp [hrh]

private lemma yDbl_eq_zDbl_at_qp (P : Params) (hP : P.Standing) (hB : P.ν * P.rl < P.rh) :
    yDbl P P.poolingThreshold = zDbl P P.poolingThreshold := by
  have hBp : 0 < P.B := (B_pos_iff hP).2 hB
  have hsum : 0 < P.Bprime + P.kappa * P.rh := by
    rw [Bprime_add_kappa_rh hP]
    exact add_pos hBp (div_pos (mul_pos (kappa_pos hP) hP.rh_pos) hP.ρ_pos)
  have hdiff := yDbl_sub_zDbl P hP P.poolingThreshold
  unfold Params.poolingThreshold at hdiff ⊢
  have hne : P.ρ * (P.Bprime + P.kappa * P.rh) ≠ 0 := ne_of_gt (mul_pos hP.ρ_pos hsum)
  have hnum : P.ρ * (P.Bprime + P.kappa * P.rh) *
      (P.kappa * P.deltaC / (P.ρ * (P.Bprime + P.kappa * P.rh))) - P.kappa * P.deltaC = 0 := by
    rw [mul_div_cancel₀ _ hne]; ring
  rw [hnum, zero_div] at hdiff
  linarith

private lemma periodTwo_of_le (P : Params) (hP : P.Standing) (hB : P.rh ≤ P.ν * P.rl)
    {q : ℝ} (hq : 0 ≤ q) :
    P.periodTwoHigh q = yPool P q ∧ P.periodTwoLow q = yPool P q ∧
    P.reducedValue q = FPool P q := by
  have hB' : P.B ≤ 0 := (B_nonpos_iff hP).2 hB
  have hnot : ¬ (P.separatingLow q < P.separatingHigh q) := by
    rw [not_lt]
    unfold Params.separatingHigh Params.separatingLow
    by_cases hk : P.ch - P.rh * q ≤ P.cl
    · simp only [if_pos hk]
      have hdiff : ySgl P q - zSgl P = (P.B / 2) * q := by rw [ySgl_eq P hP]; ring
      unfold ySgl zSgl at hdiff; nlinarith
    · simp only [if_neg hk]
      have hdiff := yDbl_sub_zDbl P hP q
      rw [Bprime_add_kappa_rh hP] at hdiff
      have hρ : P.ρ ≠ 0 := ne_of_gt hP.ρ_pos
      have hnum : P.ρ * (P.B + P.kappa * P.rh / P.ρ) * q - P.kappa * P.deltaC =
          P.ρ * P.B * q - P.kappa * (P.deltaC - P.rh * q) := by field_simp [hρ]; ring
      rw [hnum] at hdiff
      have h1 : P.ρ * P.B * q ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hP.ρ_pos) hB') hq
      have h2 : 0 < P.kappa * (P.deltaC - P.rh * q) :=
        mul_pos (kappa_pos hP) (by unfold Params.deltaC; linarith)
      have h4 : yDbl P q - zDbl P q ≤ 0 := by
        rw [hdiff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hP.ρ_pos])
      unfold yDbl zDbl at h4; linarith
  have hp1 : P.periodTwoHigh q = yPool P q := by unfold Params.periodTwoHigh yPool; simp [hnot]
  have hp2 : P.periodTwoLow q = yPool P q := by unfold Params.periodTwoLow yPool; simp [hnot]
  refine ⟨hp1, hp2, ?_⟩
  unfold Params.reducedValue
  rw [hp1, hp2]
  exact reducedObjective_pool P hP q

private lemma periodTwo_of_sep_pool (P : Params) (hP : P.Standing) (hB : P.ν * P.rl < P.rh)
    {q : ℝ} (hq : q ≤ P.poolingThreshold) :
    P.periodTwoHigh q = yPool P q ∧ P.periodTwoLow q = yPool P q ∧
    P.reducedValue q = FPool P q := by
  have ⟨_, hpk⟩ := poolingThreshold_bounds hP hB
  have hnk : ¬ (P.ch - P.rh * q ≤ P.cl) := by
    rw [kink_le_iff hP]; exact not_le.2 (lt_of_le_of_lt hq hpk)
  have hBp : 0 < P.B := (B_pos_iff hP).2 hB
  have hsum : 0 < P.Bprime + P.kappa * P.rh := by
    rw [Bprime_add_kappa_rh hP]
    exact add_pos hBp (div_pos (mul_pos (kappa_pos hP) hP.rh_pos) hP.ρ_pos)
  have hnot : ¬ (P.separatingLow q < P.separatingHigh q) := by
    rw [not_lt]
    unfold Params.separatingHigh Params.separatingLow
    simp only [if_neg hnk]
    have hdiff := yDbl_sub_zDbl P hP q
    unfold Params.poolingThreshold at hq
    have hmul0 := (le_div_iff₀ (mul_pos hP.ρ_pos hsum)).1 hq
    have hmul : P.ρ * (P.Bprime + P.kappa * P.rh) * q ≤ P.kappa * P.deltaC := by linarith
    have h4 : yDbl P q - zDbl P q ≤ 0 := by
      rw [hdiff]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hP.ρ_pos])
    unfold yDbl zDbl at h4; linarith
  have hp1 : P.periodTwoHigh q = yPool P q := by unfold Params.periodTwoHigh yPool; simp [hnot]
  have hp2 : P.periodTwoLow q = yPool P q := by unfold Params.periodTwoLow yPool; simp [hnot]
  refine ⟨hp1, hp2, ?_⟩
  unfold Params.reducedValue
  rw [hp1, hp2]
  exact reducedObjective_pool P hP q

private lemma periodTwo_of_sep_dbl (P : Params) (hP : P.Standing) (hB : P.ν * P.rl < P.rh)
    {q : ℝ} (h1 : P.poolingThreshold ≤ q) (h2 : q ≤ P.kinkPoint) :
    P.periodTwoHigh q = yDbl P q ∧ P.periodTwoLow q = zDbl P q ∧
    P.reducedValue q = FDbl P q := by
  have hBp : 0 < P.B := (B_pos_iff hP).2 hB
  have hsum : 0 < P.Bprime + P.kappa * P.rh := by
    rw [Bprime_add_kappa_rh hP]
    exact add_pos hBp (div_pos (mul_pos (kappa_pos hP) hP.rh_pos) hP.ρ_pos)
  have hzy : zDbl P q ≤ yDbl P q := by
    have hdiff := yDbl_sub_zDbl P hP q
    unfold Params.poolingThreshold at h1
    have hmul0 := (div_le_iff₀ (mul_pos hP.ρ_pos hsum)).1 h1
    have hmul : P.kappa * P.deltaC ≤ P.ρ * (P.Bprime + P.kappa * P.rh) * q := by linarith
    have h4 : 0 ≤ yDbl P q - zDbl P q := by
      rw [hdiff]; exact div_nonneg (by linarith) (by linarith [hP.ρ_pos])
    linarith
  rcases eq_or_lt_of_le h1 with rfl | h1lt
  · have ⟨hp1, hp2, hF⟩ := periodTwo_of_sep_pool P hP hB le_rfl
    have heq := yDbl_eq_zDbl_at_qp P hP hB
    have hyp : yPool P P.poolingThreshold = zDbl P P.poolingThreshold := by
      rw [yPool_eq_convex_dbl P hP, heq]; ring
    refine ⟨by rw [hp1, hyp, heq], by rw [hp2, hyp], ?_⟩
    rw [hF]; unfold FPool FDbl; rw [heq, hyp]; ring
  · rcases eq_or_lt_of_le h2 with rfl | h2lt
    · have hk_le : P.ch - P.rh * P.kinkPoint ≤ P.cl := (kink_le_iff hP _).2 le_rfl
      have hlt_sgl : zSgl P < ySgl P P.kinkPoint := by
        rw [ySgl_eq P hP]; linarith [mul_pos (div_pos hBp two_pos) (kinkPoint_pos hP)]
      have hsep : P.separatingLow P.kinkPoint < P.separatingHigh P.kinkPoint := by
        unfold Params.separatingHigh Params.separatingLow; simp only [if_pos hk_le]; exact hlt_sgl
      have hp1 : P.periodTwoHigh P.kinkPoint = yDbl P P.kinkPoint := by
        unfold Params.periodTwoHigh; simp only [if_pos hsep]
        unfold Params.separatingHigh; simp only [if_pos hk_le]
        exact ySgl_eq_yDbl_at_kink P hP
      have hp2 : P.periodTwoLow P.kinkPoint = zDbl P P.kinkPoint := by
        unfold Params.periodTwoLow; simp only [if_pos hsep]
        unfold Params.separatingLow; simp only [if_pos hk_le]
        exact zSgl_eq_zDbl_at_kink P hP
      refine ⟨hp1, hp2, ?_⟩
      unfold Params.reducedValue; rw [hp1, hp2]
      exact reducedObjective_dbl P hP le_rfl hzy
    · have hnk : ¬ (P.ch - P.rh * q ≤ P.cl) := by
        rw [kink_le_iff hP]; exact not_le.2 h2lt
      have hlt_dbl : zDbl P q < yDbl P q := by
        have hdiff := yDbl_sub_zDbl P hP q
        unfold Params.poolingThreshold at h1lt
        have hmul0 := (div_lt_iff₀ (mul_pos hP.ρ_pos hsum)).1 h1lt
        have hmul : P.kappa * P.deltaC < P.ρ * (P.Bprime + P.kappa * P.rh) * q := by linarith
        have h4 : 0 < yDbl P q - zDbl P q := by
          rw [hdiff]; exact div_pos (by linarith) (by linarith [hP.ρ_pos])
        linarith
      have hsep : P.separatingLow q < P.separatingHigh q := by
        unfold Params.separatingHigh Params.separatingLow; simp only [if_neg hnk]; exact hlt_dbl
      have hp1 : P.periodTwoHigh q = yDbl P q := by
        unfold Params.periodTwoHigh; simp only [if_pos hsep]
        unfold Params.separatingHigh; simp only [if_neg hnk]; rfl
      have hp2 : P.periodTwoLow q = zDbl P q := by
        unfold Params.periodTwoLow; simp only [if_pos hsep]
        unfold Params.separatingLow; simp only [if_neg hnk]; rfl
      refine ⟨hp1, hp2, ?_⟩
      unfold Params.reducedValue; rw [hp1, hp2]
      exact reducedObjective_dbl P hP h2 hzy

private lemma periodTwo_of_sep_sgl (P : Params) (hP : P.Standing) (hB : P.ν * P.rl < P.rh)
    {q : ℝ} (hk : P.kinkPoint ≤ q) :
    P.periodTwoHigh q = ySgl P q ∧ P.periodTwoLow q = zSgl P ∧
    P.reducedValue q = FSgl P q := by
  have hBp : 0 < P.B := (B_pos_iff hP).2 hB
  have hqpos : 0 < q := lt_of_lt_of_le (kinkPoint_pos hP) hk
  have hk_le : P.ch - P.rh * q ≤ P.cl := (kink_le_iff hP q).2 hk
  have hlt_sgl : zSgl P < ySgl P q := by
    rw [ySgl_eq P hP]; linarith [mul_pos (div_pos hBp two_pos) hqpos]
  have hsep : P.separatingLow q < P.separatingHigh q := by
    unfold Params.separatingHigh Params.separatingLow; simp only [if_pos hk_le]; exact hlt_sgl
  have hp1 : P.periodTwoHigh q = ySgl P q := by
    unfold Params.periodTwoHigh; simp only [if_pos hsep]
    unfold Params.separatingHigh; simp only [if_pos hk_le]; rfl
  have hp2 : P.periodTwoLow q = zSgl P := by
    unfold Params.periodTwoLow; simp only [if_pos hsep]
    unfold Params.separatingLow; simp only [if_pos hk_le]; rfl
  refine ⟨hp1, hp2, ?_⟩
  unfold Params.reducedValue; rw [hp1, hp2]
  exact reducedObjective_sgl P hP hk (le_of_lt hlt_sgl)

-- Strict supergradient from StrictConcaveOn + one-sided HasDerivWithinAt
private lemma strictConcaveOn_lt_right {S : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ S f)
    {x y d : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y)
    (hd : HasDerivWithinAt f d (Set.Ici x) x) :
    f y < f x + d * (y - x) := by
  have hle : ∀ u ∈ S, x < u → f u ≤ f x + d * (u - x) := by
    intro u hu hxu
    have h1 : HasDerivWithinAt (fun t : ℝ => x + (u - x) * t) (u - x) (Set.Ici 0) 0 :=
      (hasDerivAt_affine x (u - x) 0).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun t : ℝ => x + (u - x) * t) (Set.Ici 0) (Set.Ici x) := by
      intro t ht
      change x ≤ x + (u - x) * t
      nlinarith [Set.mem_Ici.1 ht]
    have hd0 : HasDerivWithinAt f d (Set.Ici x) (x + (u - x) * 0) := by
      simpa only [mul_zero, add_zero] using hd
    have hcomp : HasDerivWithinAt (fun t : ℝ => f (x + (u - x) * t)) (d * (u - x)) (Set.Ici 0) 0 :=
      hd0.comp (0 : ℝ) h1 hmaps
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.1 hcomp)
    have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext t; simp [lt_iff_le_and_ne, eq_comm]
    rw [hset] at hslope
    have htend : Filter.Tendsto (fun t : ℝ => (f (x + (u - x) * t) - f x) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (d * (u - x))) := by
      refine hslope.congr fun t => ?_
      simp [slope_def_field]
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        f u - f x ≤ (f (x + (u - x) * t) - f x) / t := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hlt := hf.2 hx hu (ne_of_lt hxu) (show 0 < 1 - t by linarith [ht.2]) ht.1
        (by ring : (1 - t) + t = 1)
      have hcomb : (1 - t) • x + t • u = x + (u - x) * t := by simp [smul_eq_mul]; ring
      rw [hcomb] at hlt
      simp only [smul_eq_mul] at hlt
      rw [le_div_iff₀ ht.1]
      linarith
    have := ge_of_tendsto htend hev
    linarith
  have hm_mem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S :=
    hf.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hm_lt : x < (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by simp [smul_eq_mul]; linarith
  have h1 := hle _ hm_mem hm_lt
  have h2 := hf.2 hx hy (ne_of_lt hxy) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  linarith

private lemma strictConcaveOn_lt_left {S : Set ℝ} {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ S f)
    {x y d : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hyx : y < x)
    (hd : HasDerivWithinAt f d (Set.Iic x) x) :
    f y < f x + d * (y - x) := by
  have hle : ∀ u ∈ S, u < x → f u ≤ f x + d * (u - x) := by
    intro u hu hux
    have h1 : HasDerivWithinAt (fun t : ℝ => x + (u - x) * t) (u - x) (Set.Ici 0) 0 :=
      (hasDerivAt_affine x (u - x) 0).hasDerivWithinAt
    have hmaps : Set.MapsTo (fun t : ℝ => x + (u - x) * t) (Set.Ici 0) (Set.Iic x) := by
      intro t ht
      change x + (u - x) * t ≤ x
      nlinarith [Set.mem_Ici.1 ht]
    have hd0 : HasDerivWithinAt f d (Set.Iic x) (x + (u - x) * 0) := by
      simpa only [mul_zero, add_zero] using hd
    have hcomp : HasDerivWithinAt (fun t : ℝ => f (x + (u - x) * t)) (d * (u - x)) (Set.Ici 0) 0 :=
      hd0.comp (0 : ℝ) h1 hmaps
    have hslope := (hasDerivWithinAt_iff_tendsto_slope.1 hcomp)
    have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 := by ext t; simp [lt_iff_le_and_ne, eq_comm]
    rw [hset] at hslope
    have htend : Filter.Tendsto (fun t : ℝ => (f (x + (u - x) * t) - f x) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (d * (u - x))) := by
      refine hslope.congr fun t => ?_
      simp [slope_def_field]
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        f u - f x ≤ (f (x + (u - x) * t) - f x) / t := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have hlt := hf.2 hx hu (ne_of_gt hux) (show 0 < 1 - t by linarith [ht.2]) ht.1
        (by ring : (1 - t) + t = 1)
      have hcomb : (1 - t) • x + t • u = x + (u - x) * t := by simp [smul_eq_mul]; ring
      rw [hcomb] at hlt
      simp only [smul_eq_mul] at hlt
      rw [le_div_iff₀ ht.1]
      linarith
    have := ge_of_tendsto htend hev
    linarith
  have hm_mem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S :=
    hf.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hm_lt : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y < x := by simp [smul_eq_mul]; linarith
  have h1 := hle _ hm_mem hm_lt
  have h2 := hf.2 hx hy (ne_of_gt hyx) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h1 h2
  linarith

private lemma hasDerivWithinAt_right_reducedValue (P : Params) (hP : P.Standing)
    {q : ℝ} (hq : 0 ≤ q) :
    HasDerivWithinAt P.reducedValue
      (if P.kinkPoint ≤ q then P.slopeRight q (P.periodTwoHigh q)
       else P.slopeRight q (P.periodTwoHigh q) + P.slopeGap (P.periodTwoHigh q) (P.periodTwoLow q))
      (Set.Ici q) q := by
  by_cases hB : P.ν * P.rl < P.rh
  · have ⟨_, hpk⟩ := poolingThreshold_bounds hP hB
    by_cases hk : P.kinkPoint ≤ q
    · simp only [if_pos hk]
      have ⟨hp1, _, hF⟩ := periodTwo_of_sep_sgl P hP hB hk
      rw [hp1]
      refine (hasDerivAt_FSgl P hP q).hasDerivWithinAt.congr_of_eventuallyEq ?_ hF
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact (periodTwo_of_sep_sgl P hP hB (le_trans hk hx)).2.2
    · simp only [if_neg hk]
      push Not at hk
      by_cases hqp : q < P.poolingThreshold
      · have ⟨hp1, hp2, hF⟩ := periodTwo_of_sep_pool P hP hB (le_of_lt hqp)
        rw [hp1, hp2]
        have hgap : P.slopeGap (yPool P q) (yPool P q) = 0 := by unfold Params.slopeGap; ring
        rw [hgap, add_zero]
        refine (hasDerivAt_FPool P hP q).hasDerivWithinAt.congr_of_eventuallyEq ?_ hF
        filter_upwards [Icc_mem_nhdsGE hqp] with x hx
        exact (periodTwo_of_sep_pool P hP hB hx.2).2.2
      · push Not at hqp
        have ⟨hp1, hp2, hF⟩ := periodTwo_of_sep_dbl P hP hB hqp (le_of_lt hk)
        rw [hp1, hp2]
        refine (hasDerivAt_FDbl P hP q).hasDerivWithinAt.congr_of_eventuallyEq ?_ hF
        filter_upwards [Icc_mem_nhdsGE hk] with x hx
        exact (periodTwo_of_sep_dbl P hP hB (le_trans hqp hx.1) hx.2).2.2
  · push Not at hB
    have ⟨hp1, hp2, hF⟩ := periodTwo_of_le P hP hB hq
    have hgap : P.slopeGap (P.periodTwoHigh q) (P.periodTwoLow q) = 0 := by
      rw [hp1, hp2]; unfold Params.slopeGap; ring
    have hd : (if P.kinkPoint ≤ q then P.slopeRight q (P.periodTwoHigh q)
        else P.slopeRight q (P.periodTwoHigh q) + P.slopeGap (P.periodTwoHigh q) (P.periodTwoLow q)) =
        P.slopeRight q (yPool P q) := by
      split_ifs
      · rw [hp1]
      · rw [hgap, hp1]; ring
    rw [hd]
    refine (hasDerivAt_FPool P hP q).hasDerivWithinAt.congr_of_eventuallyEq ?_ hF
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (periodTwo_of_le P hP hB (le_trans hq hx)).2.2

private lemma hasDerivWithinAt_left_reducedValue (P : Params) (hP : P.Standing)
    {q : ℝ} (hq : 0 < q) :
    HasDerivWithinAt P.reducedValue
      (if P.kinkPoint < q then P.slopeRight q (P.periodTwoHigh q)
       else P.slopeRight q (P.periodTwoHigh q) + P.slopeGap (P.periodTwoHigh q) (P.periodTwoLow q))
      (Set.Iic q) q := by
  by_cases hB : P.ν * P.rl < P.rh
  · have ⟨hp0, hpk⟩ := poolingThreshold_bounds hP hB
    by_cases hk : P.kinkPoint < q
    · simp only [if_pos hk]
      have ⟨hp1, _, hF⟩ := periodTwo_of_sep_sgl P hP hB (le_of_lt hk)
      rw [hp1]
      refine (hasDerivAt_FSgl P hP q).hasDerivWithinAt.congr_of_eventuallyEq ?_ hF
      filter_upwards [Icc_mem_nhdsLE hk] with x hx
      exact (periodTwo_of_sep_sgl P hP hB hx.1).2.2
    · simp only [if_neg hk]
      push Not at hk
      by_cases hqp : P.poolingThreshold < q
      · have ⟨hp1, hp2, hF⟩ := periodTwo_of_sep_dbl P hP hB (le_of_lt hqp) hk
        rw [hp1, hp2]
        refine (hasDerivAt_FDbl P hP q).hasDerivWithinAt.congr_of_eventuallyEq ?_ hF
        filter_upwards [Icc_mem_nhdsLE hqp] with x hx
        exact (periodTwo_of_sep_dbl P hP hB hx.1 (le_trans hx.2 hk)).2.2
      · push Not at hqp
        have ⟨hp1, hp2, hF⟩ := periodTwo_of_sep_pool P hP hB hqp
        rw [hp1, hp2]
        have hgap : P.slopeGap (yPool P q) (yPool P q) = 0 := by unfold Params.slopeGap; ring
        rw [hgap, add_zero]
        refine (hasDerivAt_FPool P hP q).hasDerivWithinAt.congr_of_eventuallyEq ?_ hF
        filter_upwards [Icc_mem_nhdsLE hq] with x hx
        exact (periodTwo_of_sep_pool P hP hB (le_trans hx.2 hqp)).2.2
  · push Not at hB
    have ⟨hp1, hp2, hF⟩ := periodTwo_of_le P hP hB (le_of_lt hq)
    have hgap : P.slopeGap (P.periodTwoHigh q) (P.periodTwoLow q) = 0 := by
      rw [hp1, hp2]; unfold Params.slopeGap; ring
    have hd : (if P.kinkPoint < q then P.slopeRight q (P.periodTwoHigh q)
        else P.slopeRight q (P.periodTwoHigh q) + P.slopeGap (P.periodTwoHigh q) (P.periodTwoLow q)) =
        P.slopeRight q (yPool P q) := by
      split_ifs
      · rw [hp1]
      · rw [hgap, hp1]; ring
    rw [hd]
    refine (hasDerivAt_FPool P hP q).hasDerivWithinAt.congr_of_eventuallyEq ?_ hF
    filter_upwards [Icc_mem_nhdsLE hq] with x hx
    exact (periodTwo_of_le P hP hB hx.1).2.2

private lemma candidate_periodTwo {P : Params} {q y z : ℝ} (hC : P.Candidate q y z) :
    y = P.periodTwoHigh q ∧ z = P.periodTwoLow q := by
  unfold Params.periodTwoHigh Params.periodTwoLow
  rcases hC.period_two with ⟨hlt, rfl, rfl⟩ | ⟨hle, rfl, rfl⟩
  · simp [hlt]
  · have hnot : ¬ (P.separatingLow q < P.separatingHigh q) := not_lt.2 hle
    simp [hnot]

end KinkAndPositionProof

open KinkAndPositionProof in
theorem solution (P : Params) (hP : P.Standing) (hSO : P.SecondOrder) :
    let k := P.kinkPoint
    let yk := P.periodTwoHigh k
    let zk := P.periodTwoLow k
    HasDerivWithinAt P.reducedValue (P.slopeRight k yk) (Set.Ici k) k ∧
    HasDerivWithinAt P.reducedValue (P.slopeRight k yk + P.slopeGap yk zk) (Set.Iic k) k ∧
    0 ≤ P.slopeGap yk zk ∧
    (zk < yk → 0 < P.slopeGap yk zk) ∧
    ∀ q y z, P.Candidate q y z →
      (∀ q' ∈ P.capacityDomain, P.reducedValue q' ≤ P.reducedValue q ∧
        (P.reducedValue q' = P.reducedValue q → q' = q)) ∧
      (0 < P.slopeRight k yk → k < q) ∧
      (P.slopeRight k yk + P.slopeGap yk zk < 0 → q < k) ∧
      (P.slopeRight k yk ≤ 0 ∧ 0 ≤ P.slopeRight k yk + P.slopeGap yk zk → q = k) := by
  dsimp only
  have hConc : StrictConcaveOn ℝ P.capacityDomain P.reducedValue :=
    (SupplierLearning.reduced_value_concave P hP hSO).2.1
  have hkpos : 0 < P.kinkPoint := kinkPoint_pos hP
  have hdR_k : HasDerivWithinAt P.reducedValue (P.slopeRight P.kinkPoint (P.periodTwoHigh P.kinkPoint))
      (Set.Ici P.kinkPoint) P.kinkPoint := by
    have h := hasDerivWithinAt_right_reducedValue P hP (le_of_lt hkpos)
    simpa using h
  have hdL_k : HasDerivWithinAt P.reducedValue
      (P.slopeRight P.kinkPoint (P.periodTwoHigh P.kinkPoint) +
        P.slopeGap (P.periodTwoHigh P.kinkPoint) (P.periodTwoLow P.kinkPoint))
      (Set.Iic P.kinkPoint) P.kinkPoint := by
    have h := hasDerivWithinAt_left_reducedValue P hP hkpos
    simpa using h
  have hcoeff_pos : 0 < P.kappa * P.δ * (1 - P.ρ) * P.rh :=
    mul_pos (mul_pos (mul_pos (kappa_pos hP) hP.δ_pos) (one_sub_rho_pos hP)) hP.rh_pos
  have hzk_le_yk : P.periodTwoLow P.kinkPoint ≤ P.periodTwoHigh P.kinkPoint := by
    unfold Params.periodTwoHigh Params.periodTwoLow
    split_ifs with h
    · exact le_of_lt h
    · exact le_rfl
  have hgap_nonneg : 0 ≤ P.slopeGap (P.periodTwoHigh P.kinkPoint) (P.periodTwoLow P.kinkPoint) := by
    unfold Params.slopeGap
    exact mul_nonneg (le_of_lt hcoeff_pos) (sub_nonneg.2 hzk_le_yk)
  have hgap_pos : P.periodTwoLow P.kinkPoint < P.periodTwoHigh P.kinkPoint →
      0 < P.slopeGap (P.periodTwoHigh P.kinkPoint) (P.periodTwoLow P.kinkPoint) := by
    intro hlt
    unfold Params.slopeGap
    exact mul_pos hcoeff_pos (sub_pos.2 hlt)
  refine ⟨hdR_k, hdL_k, hgap_nonneg, hgap_pos, fun q y z hC => ?_⟩
  have ⟨hy, hz⟩ := candidate_periodTwo hC
  have hq_mem : q ∈ P.capacityDomain := ⟨hC.q_nonneg, hC.capacity⟩
  have hk_mem : P.kinkPoint ∈ P.capacityDomain := kinkPoint_mem_capacityDomain hP
  have hmax : ∀ q' ∈ P.capacityDomain, P.reducedValue q' ≤ P.reducedValue q ∧
      (P.reducedValue q' = P.reducedValue q → q' = q) := by
    intro q' hq'
    rcases lt_trichotomy q' q with hlt | rfl | hgt
    · have hqpos : 0 < q := lt_of_le_of_lt hq'.1 hlt
      have hdL := hasDerivWithinAt_left_reducedValue P hP hqpos
      have hdL_nonneg : 0 ≤ (if P.kinkPoint < q then P.slopeRight q (P.periodTwoHigh q)
          else P.slopeRight q (P.periodTwoHigh q) +
            P.slopeGap (P.periodTwoHigh q) (P.periodTwoLow q)) := by
        rw [← hy, ← hz]
        rcases lt_trichotomy P.kinkPoint q with hkq | hkq | hqk
        · simp only [if_pos hkq]
          have h1 : P.ch - P.cl < P.rh * q := by
            unfold Params.kinkPoint Params.deltaC at hkq
            have := (div_lt_iff₀ hP.rh_pos).1 hkq; linarith
          rw [hC.slope_above h1]
        · rw [if_neg (not_lt.2 (le_of_eq hkq.symm))]
          have h1 : P.rh * q = P.ch - P.cl := by
            rw [← hkq]; unfold Params.kinkPoint Params.deltaC
            exact mul_div_cancel₀ _ (ne_of_gt hP.rh_pos)
          exact (hC.slope_kink h1).2
        · rw [if_neg (not_lt.2 (le_of_lt hqk))]
          have h1 : P.rh * q < P.ch - P.cl := by
            unfold Params.kinkPoint Params.deltaC at hqk
            have := (lt_div_iff₀ hP.rh_pos).1 hqk; linarith
          rw [hC.slope_below h1]
      have hstrict := strictConcaveOn_lt_left hConc hq_mem hq' hlt hdL
      have hlt_val : P.reducedValue q' < P.reducedValue q := by nlinarith
      exact ⟨le_of_lt hlt_val, fun h => absurd h (ne_of_lt hlt_val)⟩
    · exact ⟨le_rfl, fun _ => rfl⟩
    · have hdR := hasDerivWithinAt_right_reducedValue P hP hC.q_nonneg
      have hdR_nonpos : (if P.kinkPoint ≤ q then P.slopeRight q (P.periodTwoHigh q)
          else P.slopeRight q (P.periodTwoHigh q) +
            P.slopeGap (P.periodTwoHigh q) (P.periodTwoLow q)) ≤ 0 := by
        rw [← hy, ← hz]
        rcases lt_trichotomy P.kinkPoint q with hkq | hkq | hqk
        · rw [if_pos (le_of_lt hkq)]
          have h1 : P.ch - P.cl < P.rh * q := by
            unfold Params.kinkPoint Params.deltaC at hkq
            have := (div_lt_iff₀ hP.rh_pos).1 hkq; linarith
          rw [hC.slope_above h1]
        · rw [if_pos (le_of_eq hkq)]
          have h1 : P.rh * q = P.ch - P.cl := by
            rw [← hkq]; unfold Params.kinkPoint Params.deltaC
            exact mul_div_cancel₀ _ (ne_of_gt hP.rh_pos)
          exact (hC.slope_kink h1).1
        · rw [if_neg (not_le.2 hqk)]
          have h1 : P.rh * q < P.ch - P.cl := by
            unfold Params.kinkPoint Params.deltaC at hqk
            have := (lt_div_iff₀ hP.rh_pos).1 hqk; linarith
          rw [hC.slope_below h1]
      have hstrict := strictConcaveOn_lt_right hConc hq_mem hq' hgt hdR
      have hlt_val : P.reducedValue q' < P.reducedValue q := by nlinarith
      exact ⟨le_of_lt hlt_val, fun h => absurd h (ne_of_lt hlt_val)⟩
  have hfk_le_fq : P.reducedValue P.kinkPoint ≤ P.reducedValue q := (hmax P.kinkPoint hk_mem).1
  refine ⟨hmax, ?_, ?_, ?_⟩
  · intro hpos
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with rfl | hlt
    · have h1 : P.rh * P.kinkPoint = P.ch - P.cl := by
        unfold Params.kinkPoint Params.deltaC; exact mul_div_cancel₀ _ (ne_of_gt hP.rh_pos)
      have := (hC.slope_kink h1).1
      rw [hy] at this
      linarith
    · have hstrict := strictConcaveOn_lt_left hConc hk_mem hq_mem hlt hdL_k
      nlinarith
  · intro hneg
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with rfl | hgt
    · have h1 : P.rh * P.kinkPoint = P.ch - P.cl := by
        unfold Params.kinkPoint Params.deltaC; exact mul_div_cancel₀ _ (ne_of_gt hP.rh_pos)
      have := (hC.slope_kink h1).2
      rw [hy, hz] at this
      linarith
    · have hstrict := strictConcaveOn_lt_right hConc hk_mem hq_mem hgt hdR_k
      nlinarith
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy q P.kinkPoint with hlt | heq | hgt
    · have hstrict := strictConcaveOn_lt_left hConc hk_mem hq_mem hlt hdL_k
      nlinarith
    · exact heq
    · have hstrict := strictConcaveOn_lt_right hConc hk_mem hq_mem hgt hdR_k
      nlinarith
