-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.sec9_prepare
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:52:43.729807+00:00
-- url     : https://prove2.me/submissions/ee5c04ab-a7ac-4e8a-8391-4b976d7adbc6

import Theorems.hex_ae.hex_ad.Thm_IdentityTesting39_ExactRadius_eq_8_min_variance
import Definitions.hex_58.hex_cf.Def_IdentityTesting39_ExactRadius_Sec9Prior

open MeasureTheory
open scoped BigOperators
namespace DEFP

open IdentityTesting39.ExactRadius

lemma tri_nonneg (q r : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 ≤ triangularCost q r := by
  unfold triangularCost; positivity

lemma col_mono (q a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    collisionCost q a ≤ collisionCost q b := by
  unfold collisionCost
  have hb : 0 ≤ b := ha.trans hab
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg q) ha) with h | h
  · rw [← h, div_zero]; positivity
  · have h2 : 0 < q^2 + b := by nlinarith
    rw [div_le_div_iff₀ h h2]
    have : a^2*b ≤ b^2*a := by nlinarith [mul_nonneg ha hb]
    nlinarith [sq_nonneg q, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2) (sq_nonneg q)]

/-- The triangular cost decreases when a mean below `q` is moved toward `q`. -/
lemma tri_scale (q r t : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (hrq : r < q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    triangularCost q (q + t*(r-q)) ≤ triangularCost q r := by
  unfold triangularCost
  have h1 : 0 < r + q := by linarith
  have h2 : 0 < q + t*(r-q) + q := by nlinarith
  rw [div_le_div_iff₀ h2 h1]
  have hs : r - q < 0 := by linarith
  have : (q + t*(r-q) - q)^2 = t^2*(r-q)^2 := by ring
  rw [this]
  have ht2 : t^2 ≤ 1 := by nlinarith
  have hA : t^2*(r-q)^2 ≤ (r-q)^2 := by nlinarith [sq_nonneg (r-q)]
  have hB : r + q ≤ q + t*(r-q) + q := by nlinarith
  calc t^2*(r-q)^2*(r+q) ≤ (r-q)^2*(r+q) := by nlinarith
    _ ≤ (r-q)^2*(q + t*(r-q) + q) := by nlinarith [sq_nonneg (r-q)]

/-- Per-coordinate preparation (pure algebra). -/
lemma coord (q r w e d t : ℝ) (hq0 : 0 ≤ q) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hr : r = q - d + e) (hd0 : 0 ≤ d) (hdq : d ≤ q) (he0 : 0 ≤ e) (hrnn : 0 ≤ r) (hw0 : 0 ≤ w)
    (hw : 0 < q → (d+e)^2 ≤ w)
    (hsp : 0 < q → q ≤ d + e → d < q → (e-d)^2 + r^2*d/(q-d) ≤ w)
    (hde : 0 < q → d = q → e = 0) :
    ∃ ℓ u π : ℝ, (0 ≤ ℓ ∧ ℓ ≤ q ∧ q ≤ u ∧ 1/2 ≤ π ∧ π ≤ 1 ∧
      (1 - π) * (u - q) ≤ π * (q - ℓ) ∧
      (π * (ℓ - q) ^ 2 + (1 - π) * (u - q) ^ 2 < q ^ 2 / 4 →
        (u - ℓ) ^ 2 ≤ 4 * (π * (ℓ - q) ^ 2 + (1 - π) * (u - q) ^ 2))) ∧
      π * (q - ℓ) = t * d ∧
      triangularCost q (π * ℓ + (1 - π) * u) ≤ triangularCost q r ∧
      collisionCost q (π * (ℓ - q) ^ 2 + (1 - π) * (u - q) ^ 2) ≤ collisionCost q w := by
  set D := t*d with hD
  set m := min e d with hm
  set E := t*m with hE
  have hm0 : 0 ≤ m := le_min he0 hd0
  have hme : m ≤ e := min_le_left _ _
  have hmd : m ≤ d := min_le_right _ _
  have hD0 : 0 ≤ D := mul_nonneg ht0 hd0
  have hE0 : 0 ≤ E := mul_nonneg ht0 hm0
  have hED : E ≤ D := mul_le_mul_of_nonneg_left hmd ht0
  have hDd : D ≤ d := by nlinarith
  have hEm : E ≤ m := by nlinarith
  -- mean cost bound for any law with mean q - D + E
  have hmean : triangularCost q (q - D + E) ≤ triangularCost q r := by
    by_cases hed : d ≤ e
    · have : m = d := min_eq_right hed
      have : q - D + E = q := by rw [hE, hD, this]; ring
      rw [this]; unfold triangularCost; simp; exact tri_nonneg q r hq0 hrnn
    · push Not at hed
      have : m = e := min_eq_left hed.le
      have h' : q - D + E = q + t*(r-q) := by rw [hE, hD, this, hr]; ring
      rw [h']; exact tri_scale q r t hq0 hrnn (by linarith) ht0 ht1
  by_cases hD00 : D = 0
  · refine ⟨q, q, 1, ⟨hq0, le_rfl, le_rfl, by norm_num, le_rfl, by simp, by simp⟩, ?_, ?_, ?_⟩
    · simp [hD00]
    · have : (1:ℝ) * q + (1 - 1) * q = q - D + E := by
        have : E = 0 := le_antisymm (hD00 ▸ hED) hE0
        rw [this, hD00]; ring
      rw [this]; exact hmean
    · have : (1:ℝ) * (q - q) ^ 2 + (1 - 1) * (q - q) ^ 2 = 0 := by ring
      rw [this]; exact col_mono q 0 w le_rfl hw0
  have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hD00)
  have hdpos : 0 < d := by
    rcases eq_or_lt_of_le hd0 with h | h
    · rw [hD, ← h, mul_zero] at hDpos; exact absurd hDpos (lt_irrefl _)
    · exact h
  have hqpos : 0 < q := lt_of_lt_of_le hdpos hdq
  by_cases hloc : D + E ≤ q
  · -- local branch
    have hDE : 0 < D + E := by linarith
    refine ⟨q - (D+E), q + (D+E), D/(D+E), ⟨by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hDE]; linarith
    · rw [div_le_one hDE]; linarith
    · have : (1 - D/(D+E)) * (q + (D+E) - q) = E := by field_simp; ring
      rw [this]; have : D/(D+E) * (q - (q-(D+E))) = D := by
        rw [show q - (q-(D+E)) = D+E by ring]; field_simp
      rw [this]; exact hED
    · intro _
      have : D/(D+E) * (q - (D+E) - q) ^ 2 + (1 - D/(D+E)) * (q + (D+E) - q) ^ 2 = (D+E)^2 := by
        field_simp; ring
      rw [this]; nlinarith
    · rw [show q - (q-(D+E)) = D+E by ring]; field_simp
    · have : D/(D+E) * (q - (D+E)) + (1 - D/(D+E)) * (q + (D+E)) = q - D + E := by
        field_simp; ring
      rw [this]; exact hmean
    · have : D/(D+E) * (q - (D+E) - q) ^ 2 + (1 - D/(D+E)) * (q + (D+E) - q) ^ 2 = (D+E)^2 := by
        field_simp; ring
      rw [this]
      apply col_mono _ _ _ (sq_nonneg _)
      have h1 : D + E ≤ d + e := by linarith
      calc (D+E)^2 ≤ (d+e)^2 := pow_le_pow_left₀ (by linarith) h1 2
        _ ≤ w := hw hqpos
  · -- sparse branch
    push Not at hloc
    have hdlt : d < q := by
      rcases eq_or_lt_of_le hdq with h | h
      · have he := hde hqpos h
        have : m = 0 := by rw [hm, he]; exact min_eq_left hd0
        have : E = 0 := by rw [hE, this, mul_zero]
        have : D ≤ q := by rw [← h]; exact hDd
        linarith
      · exact h
    have hDq : D < q := lt_of_le_of_lt hDd hdlt
    have hqD : 0 < q - D := by linarith
    have hqd : 0 < q - d := by linarith
    refine ⟨0, q*(q - D + E)/(q - D), D/q, ⟨le_rfl, hq0, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hqD]; nlinarith
    · rw [le_div_iff₀ hqpos]; linarith
    · rw [div_le_one hqpos]; linarith
    · have : (1 - D/q) * (q*(q - D + E)/(q - D) - q) = E := by field_simp; ring
      rw [this]; have : D/q * (q - 0) = D := by rw [sub_zero]; field_simp
      rw [this]; exact hED
    · intro h
      exfalso
      have : D/q * (0 - q) ^ 2 + (1 - D/q) * (q*(q - D + E)/(q - D) - q) ^ 2 = D*q + q*E^2/(q-D) := by
        field_simp; ring
      rw [this] at h
      have : 0 ≤ q*E^2/(q-D) := by positivity
      have hD2 : q/2 < D := by linarith
      nlinarith [mul_lt_mul_of_pos_right hD2 hqpos]
    · rw [sub_zero]; field_simp
    · have : D/q * 0 + (1 - D/q) * (q*(q - D + E)/(q - D)) = q - D + E := by field_simp; ring
      rw [this]; exact hmean
    · have : D/q * (0 - q) ^ 2 + (1 - D/q) * (q*(q - D + E)/(q - D) - q) ^ 2 = D*q + q*E^2/(q-D) := by
        field_simp; ring
      rw [this]
      apply col_mono _ _ _ (by positivity)
      -- D q + q E²/(q-D) ≤ d q + q m²/(q-d) = (m-d)² + (q-d+m)² d/(q-d) ≤ (e-d)² + r² d/(q-d) ≤ w
      have hstep1 : D*q + q*E^2/(q-D) ≤ d*q + q*m^2/(q-d) := by
        have : q*E^2/(q-D) ≤ q*m^2/(q-d) := by
          rw [div_le_div_iff₀ hqD hqd]
          have hE2 : E^2 ≤ m^2 := pow_le_pow_left₀ hE0 hEm 2
          have h1 : q * E ^ 2 * (q - d) ≤ q * m ^ 2 * (q - d) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE2 hqpos.le) hqd.le
          have h2 : q * m ^ 2 * (q - d) ≤ q * m ^ 2 * (q - D) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        nlinarith
      have hid : d*q + q*m^2/(q-d) = (m-d)^2 + (q-d+m)^2*d/(q-d) := by
        field_simp; ring
      have hstep2 : (m-d)^2 + (q-d+m)^2*d/(q-d) ≤ (e-d)^2 + r^2*d/(q-d) := by
        have h1 : (m-d)^2 ≤ (e-d)^2 := by
          by_cases hed : d ≤ e
          · rw [min_eq_right hed] at hm; rw [hm]; simp; positivity
          · push Not at hed; rw [min_eq_left hed.le] at hm; rw [hm]
        have h2 : (q-d+m)^2*d/(q-d) ≤ r^2*d/(q-d) := by
          apply div_le_div_of_nonneg_right _ hqd.le
          apply mul_le_mul_of_nonneg_right _ hd0
          apply pow_le_pow_left₀ (by linarith) (by rw [hr]; linarith)
        linarith
      have hsp' := hsp hqpos (by linarith) hdlt
      linarith



lemma int_of_bdd (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ u ∂μ, u ∈ Set.Icc (0:ℝ) 1)
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ u ∈ Set.Icc (0:ℝ) 1, |f u| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (hμ.mono fun u hu => by
    rw [Real.norm_eq_abs]; exact hC u hu)

lemma moment_facts (q r w e d : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (h : ScalarMoments q r w e d) :
    r = q - d + e ∧ 0 ≤ d ∧ d ≤ q ∧ 0 ≤ e ∧ 0 ≤ w ∧
    (0 < q → (d+e)^2 ≤ w ∧ (q ≤ d + e → d < q → (e-d)^2 + r^2*d/(q-d) ≤ w) ∧
      (d = q → e = 0)) := by
  obtain ⟨μ, hP, hsupp, hr, hw, he, hd⟩ := h
  have hq0 := hq.1
  have hq1 := hq.2
  have iu : Integrable (fun u : ℝ => u) μ :=
    int_of_bdd μ hsupp _ continuous_id 1 (fun u hu => by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])
  have iu2 : Integrable (fun u : ℝ => u^2) μ :=
    int_of_bdd μ hsupp _ (continuous_pow 2) 1 (fun u hu => by
      rw [abs_le]; constructor <;> nlinarith [hu.1, hu.2])
  have iuq : Integrable (fun u : ℝ => (u - q)^2) μ :=
    int_of_bdd μ hsupp _ (by fun_prop) 1 (fun u hu => by
      rw [abs_le]; constructor <;> nlinarith [hu.1, hu.2])
  have hd0 : 0 ≤ d := by rw [hd]; exact integral_nonneg (fun u => le_max_right _ _)
  have he0 : 0 ≤ e := by rw [he]; exact integral_nonneg (fun u => le_max_right _ _)
  have hw0 : 0 ≤ w := by rw [hw]; exact integral_nonneg (fun u => sq_nonneg _)
  have hdq : d ≤ q := by
    rw [hd]
    calc ∫ u, max (q - u) 0 ∂μ ≤ ∫ _u, q ∂μ := by
          apply integral_mono_ae
          · exact int_of_bdd μ hsupp _ (by fun_prop) 1 (fun u hu => by
              rw [abs_le]; constructor
              · linarith [le_max_right (q-u) 0]
              · exact max_le (by linarith [hu.1]) zero_le_one)
          · exact integrable_const q
          · filter_upwards [hsupp] with u hu
            exact max_le (by linarith [hu.1]) hq0
      _ = q := by simp
  have hlaw : NonnegativeSecondMomentLaw μ :=
    ⟨hP, hsupp.mono fun u hu => hu.1, iu2⟩
  have hmean : scalarMean μ = r := hr.symm
  have hdef : scalarDeficit q μ = d := hd.symm
  have hexc : scalarExcess q μ = e := he.symm
  have hvar : scalarVariance μ = w - (r - q)^2 := by
    unfold scalarVariance
    rw [hmean]
    have : (fun u : ℝ => (u - r)^2) = fun u => (u - q)^2 - (2*(r-q)) * u + ((r-q)^2 + 2*(r-q)*q) := by
      funext u; ring
    rw [this, integral_add, integral_sub, integral_const_mul, ← hw, ← hr]
    · simp; ring
    · exact iuq
    · exact iu.const_mul _
    · exact iuq.sub (iu.const_mul _)
    · exact integrable_const _
  have ie : Integrable (fun u : ℝ => max (u - q) 0) μ :=
    int_of_bdd μ hsupp _ (by fun_prop) 1 (fun u hu => by
      rw [abs_le]; constructor
      · linarith [le_max_right (u-q) 0]
      · exact max_le (by linarith [hu.2]) zero_le_one)
  have id' : Integrable (fun u : ℝ => max (q - u) 0) μ :=
    int_of_bdd μ hsupp _ (by fun_prop) 1 (fun u hu => by
      rw [abs_le]; constructor
      · linarith [le_max_right (q-u) 0]
      · exact max_le (by linarith [hu.1]) zero_le_one)
  have hrde : r = q - d + e := by
    have : (fun u : ℝ => u) = fun u => q - max (q - u) 0 + max (u - q) 0 := by
      funext u
      rcases le_total u q with h | h
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rw [hr, hd, he, this, integral_add, integral_sub, integral_const]
    · simp
    · exact integrable_const _
    · exact id'
    · exact (integrable_const _).sub id'
    · exact ie
  refine ⟨hrde, hd0, hdq, he0, hw0, fun hqpos => ?_⟩
  have H := eq_8_min_variance q hqpos μ hlaw
  simp only [hmean, hdef, hexc, hvar] at H
  obtain ⟨-, h4, hv, -, hsp, hdq', -⟩ := H
  refine ⟨?_, ?_, ?_⟩
  · have := le_trans h4 hv
    have hrq : (r - q)^2 = (e - d)^2 := by rw [hrde]; ring
    nlinarith
  · intro h1 h2
    have := hsp h1 h2
    rw [this] at hv
    have hrq : (r - q)^2 = (e - d)^2 := by rw [hrde]; ring
    linarith
  · intro h; exact (hdq' h).2.1

end DEFP

open DEFP IdentityTesting39.ExactRadius in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ)
    (x : MomentFamily ι) (hq : ProbabilityVector q) (hε : 0 < ε)
    (hx : x ∈ feasibleMoments q ε .all) :
    ∃ ℓ u π : ι → ℝ, PreparedLaws q ε ℓ u π ∧
      (∑ i, triangularCost (q i) (twoPointMean ℓ u π i)) ≤ meanCost q x ∧
      (∑ i, collisionCost (q i) (twoPointDisplacement q ℓ u π i)) ≤ quadraticCost q .all x := by
  obtain ⟨hmom, hr0, -, -, hrad⟩ := hx
  simp only [quadraticCoords] at hmom hrad
  have hqI : ∀ i, q i ∈ Set.Icc (0:ℝ) 1 := fun i => by
    refine ⟨hq.1 i, ?_⟩
    rw [← hq.2]; exact Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
  have hF : ∀ i, x i 0 = q i - x i 3 + x i 2 ∧ 0 ≤ x i 3 ∧ x i 3 ≤ q i ∧ 0 ≤ x i 2 ∧ 0 ≤ x i 1 ∧
      (0 < q i → (x i 3 + x i 2)^2 ≤ x i 1 ∧
        (q i ≤ x i 3 + x i 2 → x i 3 < q i →
          (x i 2 - x i 3)^2 + (x i 0)^2 * x i 3/(q i - x i 3) ≤ x i 1) ∧
        (x i 3 = q i → x i 2 = 0)) := fun i =>
    moment_facts _ _ _ _ _ (hqI i) (hmom i (Finset.mem_univ i))
  set S := ∑ i, x i 3 with hS
  have hSpos : 0 < S := lt_of_lt_of_le hε hrad
  set t := ε / S with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hSpos]; exact hrad
  have hC : ∀ i, ∃ ℓ u π : ℝ, (0 ≤ ℓ ∧ ℓ ≤ q i ∧ q i ≤ u ∧ 1/2 ≤ π ∧ π ≤ 1 ∧
      (1 - π) * (u - q i) ≤ π * (q i - ℓ) ∧
      (π * (ℓ - q i) ^ 2 + (1 - π) * (u - q i) ^ 2 < q i ^ 2 / 4 →
        (u - ℓ) ^ 2 ≤ 4 * (π * (ℓ - q i) ^ 2 + (1 - π) * (u - q i) ^ 2))) ∧
      π * (q i - ℓ) = t * x i 3 ∧
      triangularCost (q i) (π * ℓ + (1 - π) * u) ≤ triangularCost (q i) (x i 0) ∧
      collisionCost (q i) (π * (ℓ - q i) ^ 2 + (1 - π) * (u - q i) ^ 2) ≤
        collisionCost (q i) (x i 1) := fun i => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF i
    exact coord (q i) (x i 0) (x i 1) (x i 2) (x i 3) t (hqI i).1 ht0 ht1 h1 h2 h3 h4 (hr0 i) h5
      (fun h => (h6 h).1) (fun h => (h6 h).2.1) (fun h => (h6 h).2.2)
  choose ℓ u π hP hdef hT hΦ using hC
  refine ⟨ℓ, u, π, ⟨hP, ?_⟩, ?_, ?_⟩
  · rw [Finset.sum_congr rfl (fun i _ => hdef i), ← Finset.mul_sum, ← hS, ht,
      div_mul_cancel₀ _ hSpos.ne']
  · exact Finset.sum_le_sum (fun i _ => hT i)
  · unfold quadraticCost; simp only [quadraticCoords]
    exact Finset.sum_le_sum (fun i _ => hΦ i)
