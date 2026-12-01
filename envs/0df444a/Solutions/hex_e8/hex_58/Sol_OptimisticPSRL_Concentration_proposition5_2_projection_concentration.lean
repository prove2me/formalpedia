-- Prove2me | solution 1 for OptimisticPSRL.Concentration.proposition5_2_projection_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:42:15.027126+00:00
-- url     : https://prove2.me/submissions/cd1a2e82-b3fe-4be5-97e4-666c5a41c81f

import Mathlib
import Definitions.hex_2a.hex_09.Def_OptimisticPSRL_Concentration_Setting
import Theorems.hex_3c.hex_fc.Thm_OptimisticPSRL_Concentration_proof_prop5_2_predictable_variance
import Theorems.hex_23.hex_d5.Thm_OptimisticPSRL_Concentration_proof_prop5_2_martingale_sum_eq_projection

open MeasureTheory

namespace P52Bernstein

open Set

theorem gsBern_exp_neg_le_quadratic (s : ℝ) (hs : 0 ≤ s) :
    Real.exp (-s) ≤ 1 - s + s ^ 2 / 2 := by
  have hf (x : ℝ) :
      HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    apply ((Real.hasDerivAt_exp (-x)).comp x ((hasDerivAt_id x).neg)).congr_deriv
    ring
  have hg (x : ℝ) :
      HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2) (x - 1) x := by
    apply (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const (2 : ℝ))).congr_deriv
    simp only [id_eq]
    ring
  have hbound (x : ℝ) : -Real.exp (-x) ≤ x - 1 := by
    have hexp := Real.add_one_le_exp (-x)
    linarith
  exact image_le_of_deriv_right_le_deriv_boundary
    (a := 0) (b := s)
    (f := fun x : ℝ => Real.exp (-x))
    (f' := fun x : ℝ => -Real.exp (-x))
    (B := fun x : ℝ => 1 - x + x ^ 2 / 2)
    (B' := fun x : ℝ => x - 1)
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt)
    (by simp)
    (fun x _ => (hg x).continuousAt.continuousWithinAt)
    (fun x _ => (hg x).hasDerivWithinAt)
    (fun x _ => hbound x)
    (show s ∈ Icc 0 s from ⟨hs, le_rfl⟩)

theorem gsBern_factorial_ge (k : ℕ) : 2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h3 : 3 ≤ k + 2 + 1 := by omega
    rw [show k + 1 + 2 = k + 2 + 1 by ring]
    calc 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by ring
      _ ≤ (k + 2 + 1) * (k + 2).factorial := Nat.mul_le_mul h3 ih
      _ = (k + 2 + 1).factorial := (Nat.factorial_succ (k + 2)).symm

/-- Series bound for `0 ≤ y < 3`: `exp y ≤ 1 + y + (y²/2)·(1 - y/3)⁻¹`. -/
theorem gsBern_exp_le_of_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy3 : y < 3) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 * (1 - y / 3)⁻¹ := by
  have hs : HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp y
  have hshift := (hasSum_nat_add_iff' 2).mpr hs
  have hgeom := (hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ y / 3)
    (by linarith : y / 3 < 1)).mul_left (y ^ 2 / 2)
  have key : ∀ k : ℕ, y ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ y ^ 2 / 2 * (y / 3) ^ k := by
    intro k
    have hf : (2 * 3 ^ k : ℝ) ≤ ((k + 2).factorial : ℝ) := by
      exact_mod_cast gsBern_factorial_ge k
    have hpos : (0 : ℝ) < 2 * 3 ^ k := by positivity
    calc y ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ y ^ (k + 2) / (2 * 3 ^ k) :=
          div_le_div_of_nonneg_left (by positivity) hpos hf
      _ = y ^ 2 / 2 * (y / 3) ^ k := by
          rw [div_pow]
          ring
  have hle := hasSum_le key hshift hgeom
  have hfirst : ∑ i ∈ Finset.range 2, y ^ i / (i.factorial : ℝ) = 1 + y := by
    norm_num [Finset.sum_range_succ]
  rw [hfirst] at hle
  linarith

/-- **Bernstein remainder.** For `0 ≤ κ < 3` and `y ≤ κ`,
`exp y ≤ 1 + y + y² / (2 (1 - κ/3))`. -/
theorem exp_le_bernstein {κ y : ℝ} (hκ0 : 0 ≤ κ) (hκ3 : κ < 3) (hy : y ≤ κ) :
    Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - κ / 3)) := by
  have hd : 0 < 2 * (1 - κ / 3) := by linarith
  rcases le_or_gt y 0 with hy0 | hy0
  · have h := gsBern_exp_neg_le_quadratic (-y) (by linarith)
    rw [neg_neg] at h
    have hhalf : y ^ 2 / 2 ≤ y ^ 2 / (2 * (1 - κ / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg y) hd (by linarith)
    linarith
  · have h := gsBern_exp_le_of_nonneg hy0.le (by linarith : y < 3)
    have h2 : y ^ 2 / 2 * (1 - y / 3)⁻¹ ≤ y ^ 2 / (2 * (1 - κ / 3)) := by
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left (sq_nonneg y) hd (by linarith)
    linarith

theorem positive_variance_optimizer (b ε V : ℝ) (hb : 0 < b)
    (hε : 0 < ε) (hV : 0 < V) :
    let lam := ε / (V + b * ε / 3)
    0 < lam ∧ lam * b < 3 ∧
      0 ≤ 1 / (2 * (1 - lam * b / 3)) ∧
      -lam * ε + 1 / (2 * (1 - lam * b / 3)) * lam ^ 2 * V =
        -ε ^ 2 / (2 * V + 2 * b * ε / 3) := by
  let d : ℝ := V + b * ε / 3
  let lam : ℝ := ε / d
  let r : ℝ := 1 - lam * b / 3
  have hd : 0 < d := by
    dsimp only [d]
    positivity
  have hlam0 : 0 < lam := div_pos hε hd
  have hlamd : lam * d = ε := by
    dsimp only [lam]
    field_simp [hd.ne']
  have hlamb : lam * b < 3 := by
    dsimp only [lam]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hd).2
    dsimp only [d]
    nlinarith
  have hr : 0 < r := by
    dsimp only [r]
    linarith
  have hrd : r * d = V := by
    calc
      r * d = d - (lam * d) * b / 3 := by dsimp only [r]; ring
      _ = V := by rw [hlamd]; dsimp only [d]; ring
  have hcr : (1 / (2 * r)) * r = 1 / 2 := by
    calc
      (1 / (2 * r)) * r = (2 : ℝ)⁻¹ * (r⁻¹ * r) := by
        rw [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = 1 / 2 := by rw [inv_mul_cancel₀ hr.ne']; norm_num
  have hcV : (1 / (2 * r)) * V = d / 2 := by
    calc
      (1 / (2 * r)) * V = (1 / (2 * r)) * (r * d) := by rw [hrd]
      _ = ((1 / (2 * r)) * r) * d := by ring
      _ = d / 2 := by rw [hcr]; ring
  have hquad : (1 / (2 * r)) * lam ^ 2 * V = lam * ε / 2 := by
    calc
      (1 / (2 * r)) * lam ^ 2 * V = ((1 / (2 * r)) * V) * lam ^ 2 := by ring
      _ = (d / 2) * lam ^ 2 := by rw [hcV]
      _ = (lam * d) * lam / 2 := by ring
      _ = lam * ε / 2 := by rw [hlamd]; ring
  have hhalf : -(lam * ε) / 2 = -ε ^ 2 / (2 * d) := by
    dsimp only [lam]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hden : 2 * V + 2 * b * ε / 3 = 2 * d := by
    dsimp only [d]
    ring
  have hexponent :
      -lam * ε + 1 / (2 * r) * lam ^ 2 * V =
        -ε ^ 2 / (2 * V + 2 * b * ε / 3) := by
    calc
      -lam * ε + 1 / (2 * r) * lam ^ 2 * V = -(lam * ε) / 2 := by
        rw [hquad]
        ring
      _ = -ε ^ 2 / (2 * d) := hhalf
      _ = -ε ^ 2 / (2 * V + 2 * b * ε / 3) := by rw [hden]
  exact ⟨hlam0, hlamb, one_div_nonneg.mpr (mul_nonneg (by norm_num) hr.le), hexponent⟩

theorem zero_variance_optimizer (b ε : ℝ) (hb : 0 < b) (hε : 0 < ε) :
    let lam := 3 / (2 * b)
    0 < lam ∧ lam * b < 3 ∧
      0 ≤ 1 / (2 * (1 - lam * b / 3)) ∧
      -lam * ε = -ε ^ 2 / (2 * b * ε / 3) := by
  let lam : ℝ := 3 / (2 * b)
  have hlam0 : 0 < lam := by
    dsimp only [lam]
    positivity
  have hlamb : lam * b = 3 / 2 := by
    dsimp only [lam]
    field_simp [hb.ne']
  have hlam3 : lam * b < 3 := by rw [hlamb]; norm_num
  have hr : 0 < 1 - lam * b / 3 := by linarith
  have hden : 0 < 2 * b * ε / 3 := by positivity
  have hexponent : -lam * ε = -ε ^ 2 / (2 * b * ε / 3) := by
    apply (eq_div_iff hden.ne').2
    calc
      (-lam * ε) * (2 * b * ε / 3) = -(lam * b) * (2 / 3) * ε ^ 2 := by ring
      _ = -ε ^ 2 := by rw [hlamb]; ring
  exact ⟨hlam0, hlam3, one_div_nonneg.mpr (mul_nonneg (by norm_num) hr.le), hexponent⟩



theorem measure_event_eq_zero_of_variance_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (S W : Ω → ℝ) (hW0 : 0 ≤ᵐ[P] W) (ε V : ℝ) (hV : V < 0) :
    P {ω | ε ≤ S ω ∧ W ω ≤ V} = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp hW0)
  intro ω hω hnonneg
  change ε ≤ S ω ∧ W ω ≤ V at hω
  change 0 ≤ W ω at hnonneg
  exact (not_le_of_gt hV) (hnonneg.trans hω.2)

theorem real_event_eq_zero_of_variance_neg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (S W : Ω → ℝ) (hW0 : 0 ≤ᵐ[P] W) (ε V : ℝ) (hV : V < 0) :
    P.real {ω | ε ≤ S ω ∧ W ω ≤ V} = 0 := by
  show (P {ω | ε ≤ S ω ∧ W ω ≤ V}).toReal = 0
  rw [measure_event_eq_zero_of_variance_neg P S W hW0 ε V hV, ENNReal.toReal_zero]



theorem chernoff_fixed_parameter {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsFiniteMeasure P] (S W : Ω → ℝ)
    (ε V c lam : ℝ) (hc : 0 ≤ c) (hlam : 0 ≤ lam)
    (hZint : Integrable (fun ω => Real.exp (lam * S ω - c * lam ^ 2 * W ω)) P)
    (hZmean : (∫ ω, Real.exp (lam * S ω - c * lam ^ 2 * W ω) ∂P) ≤ 1) :
    P.real {ω | ε ≤ S ω ∧ W ω ≤ V} ≤
      Real.exp (-lam * ε + c * lam ^ 2 * V) := by
  let a : ℝ := lam * ε - c * lam ^ 2 * V
  let Z : Ω → ℝ := fun ω => Real.exp (lam * S ω - c * lam ^ 2 * W ω)
  have hsub : {ω | ε ≤ S ω ∧ W ω ≤ V} ⊆ {ω | Real.exp a ≤ Z ω} := by
    intro ω hω
    apply Real.exp_le_exp.mpr
    exact sub_le_sub (mul_le_mul_of_nonneg_left hω.1 hlam)
      (mul_le_mul_of_nonneg_left hω.2 (mul_nonneg hc (sq_nonneg lam)))
  have hmarkov : Real.exp a * P.real {ω | Real.exp a ≤ Z ω} ≤ 1 := by
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω => (Real.exp_pos _).le) hZint (Real.exp a)).trans hZmean
  have hbound : P.real {ω | Real.exp a ≤ Z ω} ≤ 1 / Real.exp a := by
    apply (le_div_iff₀ (Real.exp_pos a)).mpr
    simpa only [mul_comm] using hmarkov
  calc
    P.real {ω | ε ≤ S ω ∧ W ω ≤ V} ≤
        P.real {ω | Real.exp a ≤ Z ω} := measureReal_mono hsub
    _ ≤ 1 / Real.exp a := hbound
    _ = Real.exp (-lam * ε + c * lam ^ 2 * V) := by
      rw [one_div, ← Real.exp_neg]
      congr 1
      dsimp only [a]
      ring



theorem chernoff_bernstein {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (S W : Ω → ℝ) (hW0 : 0 ≤ᵐ[P] W)
    (b : ℝ) (hb : 0 < b) (ε V : ℝ) (hε : 0 < ε)
    (hproc : ∀ lam : ℝ, 0 < lam → lam * b < 3 →
      Integrable (fun ω => Real.exp (lam * S ω -
        1 / (2 * (1 - lam * b / 3)) * lam ^ 2 * W ω)) P ∧
      (∫ ω, Real.exp (lam * S ω -
        1 / (2 * (1 - lam * b / 3)) * lam ^ 2 * W ω) ∂P) ≤ 1) :
    P.real {ω | ε ≤ S ω ∧ W ω ≤ V} ≤
      Real.exp (-ε ^ 2 / (2 * V + 2 * b * ε / 3)) := by
  rcases lt_trichotomy V 0 with hVneg | hVzero | hVpos
  · rw [real_event_eq_zero_of_variance_neg P S W hW0 ε V hVneg]
    exact (Real.exp_pos _).le
  · subst V
    obtain ⟨hlam0, hlamb, hc, hexp⟩ :=
      zero_variance_optimizer b ε hb hε
    obtain ⟨hZint, hZmean⟩ := hproc (3 / (2 * b)) hlam0 hlamb
    calc
      P.real {ω | ε ≤ S ω ∧ W ω ≤ (0 : ℝ)} ≤
          Real.exp (-(3 / (2 * b)) * ε +
            1 / (2 * (1 - (3 / (2 * b)) * b / 3)) *
              (3 / (2 * b)) ^ 2 * 0) :=
        chernoff_fixed_parameter P S W ε 0
          (1 / (2 * (1 - (3 / (2 * b)) * b / 3))) (3 / (2 * b))
          hc hlam0.le hZint hZmean
      _ = Real.exp (-ε ^ 2 / (2 * 0 + 2 * b * ε / 3)) := by
        simpa only [mul_zero, add_zero, zero_add] using congrArg Real.exp hexp
  · obtain ⟨hlam0, hlamb, hc, hexp⟩ :=
      positive_variance_optimizer b ε V hb hε hVpos
    obtain ⟨hZint, hZmean⟩ := hproc (ε / (V + b * ε / 3)) hlam0 hlamb
    calc
      P.real {ω | ε ≤ S ω ∧ W ω ≤ V} ≤
          Real.exp (-(ε / (V + b * ε / 3)) * ε +
            1 / (2 * (1 - (ε / (V + b * ε / 3)) * b / 3)) *
              (ε / (V + b * ε / 3)) ^ 2 * V) :=
        chernoff_fixed_parameter P S W ε V
          (1 / (2 * (1 - (ε / (V + b * ε / 3)) * b / 3)))
          (ε / (V + b * ε / 3)) hc hlam0.le hZint hZmean
      _ = Real.exp (-ε ^ 2 / (2 * V + 2 * b * ε / 3)) :=
        congrArg Real.exp hexp

open OptimisticPSRL.Concentration

theorem cat_isProb {S : ℕ} (p : Fin S → ℝ) (hp : IsProbVec p) :
    IsProbabilityMeasure (cat p) := by
  constructor
  simp only [cat, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp.1 i), hp.2, ENNReal.ofReal_one]

theorem integral_cat {S : ℕ} (p : Fin S → ℝ) (hp : IsProbVec p) (f : Fin S → ℝ) :
    ∫ x, f x ∂(cat p) = ∑ i, p i * f i := by
  unfold cat
  rw [integral_finsetSum_measure
    (fun i _ => (Integrable.of_finite (μ := Measure.dirac i)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp.1 i), smul_eq_mul]

/-- One factor of the moment generating function. -/
theorem step_le {S : ℕ} (p : Fin S → ℝ) (hp : IsProbVec p) (Y : Fin S → ℝ) (b lam : ℝ)
    (hb : 0 < b) (hY : ∀ x, |Y x| ≤ b) (hmean : ∑ x, p x * Y x = 0) (hlam0 : 0 < lam)
    (hlamb : lam * b < 3) :
    ∑ x, p x * Real.exp (lam * Y x -
      1 / (2 * (1 - lam * b / 3)) * lam ^ 2 * (∑ y, p y * Y y ^ 2)) ≤ 1 := by
  set c := 1 / (2 * (1 - lam * b / 3)) with hc
  set σ := ∑ y, p y * Y y ^ 2 with hσ
  set u := c * lam ^ 2 * σ with hu
  have hc0 : 0 ≤ c := one_div_nonneg.mpr (by linarith)
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun y _ => mul_nonneg (hp.1 y) (sq_nonneg _)
  have key : ∀ x, p x * Real.exp (lam * Y x - u) ≤
      Real.exp (-u) * (p x * (1 + lam * Y x + c * lam ^ 2 * Y x ^ 2)) := by
    intro x
    rw [sub_eq_add_neg, Real.exp_add]
    have hy : lam * Y x ≤ lam * b :=
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hY x)) hlam0.le
    have hB := exp_le_bernstein (mul_nonneg hlam0.le hb.le) hlamb hy
    have heq : (lam * Y x) ^ 2 / (2 * (1 - lam * b / 3)) = c * lam ^ 2 * Y x ^ 2 := by
      rw [hc]; ring
    rw [heq] at hB
    have := mul_le_mul_of_nonneg_left hB (mul_nonneg (hp.1 x) (Real.exp_pos (-u)).le)
    nlinarith [this]
  calc ∑ x, p x * Real.exp (lam * Y x - u)
      ≤ ∑ x, Real.exp (-u) * (p x * (1 + lam * Y x + c * lam ^ 2 * Y x ^ 2)) :=
        Finset.sum_le_sum fun x _ => key x
    _ = Real.exp (-u) * (1 + u) := by
        rw [← Finset.mul_sum]
        congr 1
        have : ∑ x, p x * (1 + lam * Y x + c * lam ^ 2 * Y x ^ 2) =
            ∑ x, p x + lam * ∑ x, p x * Y x + c * lam ^ 2 * σ := by
          rw [hσ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          ring
        rw [this, hp.2, hmean, hu]; ring
    _ ≤ Real.exp (-u) * Real.exp u :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- The moment generating function bound for the sum of `n` iid draws. -/
theorem mgf_le {S n : ℕ} (p : Fin S → ℝ) (hp : IsProbVec p) (Y : Fin S → ℝ) (b lam : ℝ)
    (hb : 0 < b) (hY : ∀ x, |Y x| ≤ b) (hmean : ∑ x, p x * Y x = 0) (hlam0 : 0 < lam)
    (hlamb : lam * b < 3) :
    ∫ ω, Real.exp (lam * (∑ t, Y (ω t)) -
      1 / (2 * (1 - lam * b / 3)) * lam ^ 2 * (n * ∑ y, p y * Y y ^ 2)) ∂(trialsLaw n p) ≤ 1 := by
  have := cat_isProb p hp
  set c := 1 / (2 * (1 - lam * b / 3))
  set σ := ∑ y, p y * Y y ^ 2
  have hfun : (fun ω : Fin n → Fin S => Real.exp (lam * (∑ t, Y (ω t)) - c * lam ^ 2 * (n * σ)))
      = fun ω => ∏ t, (fun x : Fin S => Real.exp (lam * Y x - c * lam ^ 2 * σ)) (ω t) := by
    funext ω
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hpow := integral_fintype_prod_eq_pow (ι := Fin n)
    (fun x : Fin S => Real.exp (lam * Y x - c * lam ^ 2 * σ)) (μ := cat p)
  rw [hfun, trialsLaw]
  erw [hpow]
  rw [integral_cat p hp]
  apply pow_le_one₀
  · exact Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) (Real.exp_pos _).le
  · exact step_le p hp Y b lam hb hY hmean hlam0 hlamb

theorem trialsLaw_isProb {S n : ℕ} (p : Fin S → ℝ) (hp : IsProbVec p) :
    IsProbabilityMeasure (trialsLaw n p) := by
  have := cat_isProb p hp
  unfold trialsLaw
  infer_instance

/-- **Bernstein's inequality** (one-sided) for the sum of `n` iid draws of a bounded centred
function of a categorical variable. -/
theorem one_sided {S n : ℕ} (p : Fin S → ℝ) (hp : IsProbVec p) (Y : Fin S → ℝ) (b : ℝ)
    (hb : 0 < b) (hY : ∀ x, |Y x| ≤ b) (hmean : ∑ x, p x * Y x = 0) (ε : ℝ) (hε : 0 < ε) :
    (trialsLaw n p).real {ω | ε ≤ ∑ t, Y (ω t)} ≤
      Real.exp (-ε ^ 2 / (2 * (n * ∑ y, p y * Y y ^ 2) + 2 * b * ε / 3)) := by
  have := trialsLaw_isProb (n := n) p hp
  have h := chernoff_bernstein (trialsLaw n p) (fun ω => ∑ t, Y (ω t))
    (fun _ => (n : ℝ) * ∑ y, p y * Y y ^ 2)
    (ae_of_all _ fun _ => mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun y _ => mul_nonneg (hp.1 y) (sq_nonneg _)))
    b hb ε ((n : ℝ) * ∑ y, p y * Y y ^ 2) hε
    (fun lam hlam0 hlamb => ⟨Integrable.of_finite, mgf_le p hp Y b lam hb hY hmean hlam0 hlamb⟩)
  simpa only [le_refl, and_true] using h

/-- `p̂` of a single trial with outcome `x` is the one-hot vector at `x`. -/
theorem phat_single {S : ℕ} (x i : Fin S) :
    phat (fun _ : Fin 1 => x) i = if x = i then 1 else 0 := by
  unfold phat
  by_cases hx : x = i <;> simp [hx]

/-- The variance of `h` under `p`, written in stick-breaking form. -/
theorem variance_identity {S : ℕ} (p h : Fin S → ℝ) (hp : IsProbVec p) :
    ∑ x, p x * (h x - ∑ j, p j * h j) ^ 2 =
      ∑ i ∈ belowLast S, gammaCoef p i * cCoef p h i ^ 2 := by
  have hv := proof_prop5_2_predictable_variance 1 p h hp
  rw [Fin.sum_univ_one, integral_cat p hp] at hv
  have hpt : ∀ x, p x * (∑ i, Zcoord p h i x) ^ 2 = p x * (h x - ∑ j, p j * h j) ^ 2 := by
    intro x
    rcases (hp.1 x).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hm := (proof_prop5_2_martingale_sum_eq_projection p h hp one_pos
        (fun _ : Fin 1 => x) (fun _ => hpos))
      have h1 := hm.1.trans (hm.2.1.trans hm.2.2)
      rw [Fin.sum_univ_one, Nat.cast_one, div_one] at h1
      rw [h1]
      congr 2
      simp only [phat_single, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_congr rfl fun x _ => (hpt x).symm, hv]
  rw [Finset.sum_congr rfl (g := fun i => gammaCoef p i * cCoef p h i ^ 2)
    (fun i _ => by push_cast; ring)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hlast : tailAfter p i = 0 := by
    unfold tailAfter
    apply Finset.sum_eq_zero
    intro j hj
    simp only [belowLast, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have := j.isLt
    have : (i : ℕ) < j := hj
    omega
  simp [gammaCoef, hlast]

/-- `(p̂ − p)ᵀh` is the average of the centred values `h(ω_t) − pᵀh`. -/
theorem sum_identity {S n : ℕ} (p h : Fin S → ℝ) (hp : IsProbVec p) (hn : 0 < n)
    (ω : Fin n → Fin S) :
    ∑ i, (phat ω i - p i) * h i = (∑ t, (h (ω t) - ∑ j, p j * h j)) / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hfib : ∑ t, h (ω t) = ∑ i, ((Finset.univ.filter (fun t => ω t = i)).card : ℝ) * h i := by
    rw [← Finset.sum_fiberwise Finset.univ ω (fun t => h (ω t))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => h i) (fun t ht => by
      simp only [Finset.mem_filter] at ht; rw [ht.2]), Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  simp only [phat, sub_mul, Finset.sum_sub_distrib]
  rw [eq_div_iff hnpos.ne', sub_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  · ring

theorem abs_dev_le {S : ℕ} (p h : Fin S → ℝ) (D : ℝ) (hp : IsProbVec p)
    (hD : ∀ i i', |h i - h i'| ≤ D) (x : Fin S) :
    |h x - ∑ j, p j * h j| ≤ D := by
  have : h x - ∑ j, p j * h j = ∑ j, p j * (h x - h j) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
  rw [this]
  calc |∑ j, p j * (h x - h j)| ≤ ∑ j, |p j * (h x - h j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, p j * D := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (hp.1 j)]
        exact mul_le_mul_of_nonneg_left (hD x j) (hp.1 j)
    _ = D := by rw [← Finset.sum_mul, hp.2, one_mul]

end P52Bernstein

open OptimisticPSRL.Concentration in
theorem solution {S n : ℕ} (p h : Fin S → ℝ) (D ρ : ℝ)
    (hp : IsProbVec p) (hD : ∀ i i', |h i - h i'| ≤ D) (hn : 96 ≤ n) (hρ0 : 0 < ρ)
    (hρ1 : ρ < 1) :
    ENNReal.ofReal (1 - ρ) ≤
      trialsLaw n p {ω | |∑ i, (phat ω i - p i) * h i| ≤
        2 * Real.sqrt (Real.log (n / ρ) *
            ∑ i ∈ belowLast S, gammaCoef p i * cCoef p h i ^ 2 / n) +
          3 * D * (Real.log (2 / ρ) / n)} := by
  have hP := P52Bernstein.trialsLaw_isProb (n := n) p hp
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  set μh := ∑ j, p j * h j with hμh
  set Y : Fin S → ℝ := fun x => h x - μh with hYdef
  set σ := ∑ x, p x * Y x ^ 2 with hσdef
  have hσ : ∑ i ∈ belowLast S, gammaCoef p i * cCoef p h i ^ 2 / n = σ / n := by
    rw [← Finset.sum_div, ← P52Bernstein.variance_identity p h hp]
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun x _ => mul_nonneg (hp.1 x) (sq_nonneg _)
  have hY : ∀ x, |Y x| ≤ D := fun x => P52Bernstein.abs_dev_le p h D hp hD x
  have hmean : ∑ x, p x * Y x = 0 := by
    simp only [hYdef, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul, hμh]
    simp only [sub_self]
  have hA : ∀ ω : Fin n → Fin S, ∑ i, (phat ω i - p i) * h i = (∑ t, Y (ω t)) / n :=
    fun ω => P52Bernstein.sum_identity p h hp hn0 ω
  have h2ρ : 1 < 2 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
  set L := Real.log (n / ρ) with hL
  set L' := Real.log (2 / ρ) with hL'
  have hL'0 : 0 < L' := Real.log_pos h2ρ
  have hLL : L' ≤ L := Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (by norm_cast; omega) hρ0.le)
  rw [hσ]
  set T := 2 * Real.sqrt (L * (σ / n)) + 3 * D * (L' / n) with hT
  set G := {ω : Fin n → Fin S | |∑ i, (phat ω i - p i) * h i| ≤ T} with hG
  have hD0 : 0 ≤ D := by
    have hS : 0 < S := by
      rcases Nat.eq_zero_or_pos S with h0 | h0
      · subst h0; have := hp.2; simp at this
      · exact h0
    simpa using hD ⟨0, hS⟩ ⟨0, hS⟩
  have hGm : MeasurableSet G := (Set.toFinite G).measurableSet
  rcases hD0.eq_or_lt with hD0 | hDpos
  · have hGu : G = Set.univ := by
      ext ω
      simp only [hG, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rw [hA ω]
      have hz : ∀ t, Y (ω t) = 0 := fun t => abs_nonpos_iff.mp (hD0 ▸ hY (ω t))
      simp only [hz, Finset.sum_const_zero, zero_div, abs_zero, hT, ← hD0, mul_zero, zero_mul,
        add_zero]
      positivity
    rw [hGu, measure_univ]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  · set ε := Real.sqrt (2 * (n * σ) * L') + 2 * D / 3 * L' with hε
    have hε0 : 0 < ε := by positivity
    have hLσ : 0 ≤ L * (σ / n) := mul_nonneg (hL'0.le.trans hLL) (div_nonneg hσ0 hnpos.le)
    have hs1 : Real.sqrt (2 * (n * σ) * L') ≤ n * (2 * Real.sqrt (L * (σ / n))) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt hLσ]
      have : (n : ℝ) ^ 2 * (2 ^ 2 * (L * (σ / n))) = 4 * n * L * σ := by
        field_simp; ring
      rw [this]
      nlinarith [mul_nonneg hnpos.le hσ0, mul_le_mul_of_nonneg_left hLL (mul_nonneg hnpos.le hσ0)]
    have hεT : ε ≤ n * T := by
      have : n * T = n * (2 * Real.sqrt (L * (σ / n))) + 3 * D * L' := by
        rw [hT]; field_simp
      rw [this, hε]
      nlinarith [mul_pos hDpos hL'0]
    have hsub : Gᶜ ⊆ {ω | ε ≤ ∑ t, Y (ω t)} ∪ {ω | ε ≤ ∑ t, (fun x => -Y x) (ω t)} := by
      intro ω hω
      simp only [hG, Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω
      rw [hA ω, abs_div, abs_of_pos hnpos, lt_div_iff₀ hnpos] at hω
      simp only [Set.mem_union, Set.mem_setOf_eq, Finset.sum_neg_distrib]
      rcases le_total 0 (∑ t, Y (ω t)) with hs | hs
      · left; rw [abs_of_nonneg hs] at hω; nlinarith
      · right; rw [abs_of_nonpos hs] at hω; nlinarith
    have hexp : Real.exp (-ε ^ 2 / (2 * (n * σ) + 2 * D * ε / 3)) ≤ ρ / 2 := by
      have hden : 0 < 2 * (n * σ) + 2 * D * ε / 3 := by positivity
      have hr0 : 0 ≤ Real.sqrt (2 * (n * σ) * L') := Real.sqrt_nonneg _
      have hr2 : Real.sqrt (2 * (n * σ) * L') ^ 2 = 2 * (n * σ) * L' :=
        Real.sq_sqrt (by positivity)
      calc Real.exp (-ε ^ 2 / (2 * (n * σ) + 2 * D * ε / 3)) ≤ Real.exp (-L') := by
            apply Real.exp_le_exp.mpr
            rw [div_le_iff₀ hden]
            rw [hε]
            nlinarith [mul_nonneg (mul_nonneg hDpos.le hL'0.le) hr0]
        _ = ρ / 2 := by
            rw [Real.exp_neg, hL', Real.exp_log (by positivity)]
            field_simp
    have h1 := P52Bernstein.one_sided (n := n) p hp Y D hDpos hY hmean ε hε0
    have h2 := P52Bernstein.one_sided (n := n) p hp (fun x => -Y x) D hDpos
      (fun x => by simpa only [abs_neg] using hY x)
      (by simp only [mul_neg, Finset.sum_neg_distrib, hmean, neg_zero]) ε hε0
    simp only [neg_sq] at h2
    rw [← hσdef] at h1 h2
    have hbad : (trialsLaw n p).real Gᶜ ≤ ρ :=
      (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))
    have hc := measureReal_compl (μ := trialsLaw n p) hGm
    rw [probReal_univ] at hc
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
