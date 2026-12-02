-- Prove2me | solution 1 for LefebvreVariations.borsuk_plane
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T17:45:36.783262+00:00
-- url     : https://prove2.me/submissions/fca894e8-7bc6-452d-8061-0f0ae60e8716

import Mathlib

set_option autoImplicit false

section BorsukPlaneHelpers

private noncomputable def unitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.cos θ) • EuclideanSpace.single 0 (1 : ℝ) + (Real.sin θ) • EuclideanSpace.single 1 (1 : ℝ)

private lemma unitVec_zero (θ : ℝ) : unitVec θ 0 = Real.cos θ := by simp [unitVec]
private lemma unitVec_one (θ : ℝ) : unitVec θ 1 = Real.sin θ := by simp [unitVec]

private lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, unitVec_zero, unitVec_one, Real.cos_sq_add_sin_sq]

private lemma continuous_unitVec : Continuous unitVec := by unfold unitVec; fun_prop

private lemma inner_unitVec (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    inner ℝ x (unitVec θ) = x 0 * Real.cos θ + x 1 * Real.sin θ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [unitVec_zero, unitVec_one, mul_comm]

private lemma inner_unitVec_unitVec (θ₁ θ₂ : ℝ) :
    inner ℝ (unitVec θ₁) (unitVec θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [inner_unitVec, unitVec_zero, unitVec_one, Real.cos_sub]

private lemma unitVec_add_pi (θ : ℝ) : unitVec (θ + Real.pi) = - unitVec θ := by
  ext i; fin_cases i
  · change unitVec (θ + Real.pi) 0 = - unitVec θ 0; simp [unitVec_zero, Real.cos_add_pi]
  · change unitVec (θ + Real.pi) 1 = - unitVec θ 1; simp [unitVec_one, Real.sin_add_pi]

private lemma unitVec_add_two_pi (θ : ℝ) : unitVec (θ + 2 * Real.pi) = unitVec θ := by
  ext i; fin_cases i
  · change unitVec (θ + 2 * Real.pi) 0 = unitVec θ 0; simp [unitVec_zero, Real.cos_add_two_pi]
  · change unitVec (θ + 2 * Real.pi) 1 = unitVec θ 1; simp [unitVec_one, Real.sin_add_two_pi]

private lemma unitVec_add_pi3 (θ : ℝ) :
    unitVec (θ + Real.pi / 3) = (1 / 2 : ℝ) • unitVec θ + (Real.sqrt 3 / 2) • unitVec (θ + Real.pi / 2) := by
  ext i; fin_cases i
  · change unitVec (θ + Real.pi / 3) 0 = (1 / 2 : ℝ) * unitVec θ 0 + (Real.sqrt 3 / 2) * unitVec (θ + Real.pi / 2) 0
    simp only [unitVec_zero, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  · change unitVec (θ + Real.pi / 3) 1 = (1 / 2 : ℝ) * unitVec θ 1 + (Real.sqrt 3 / 2) * unitVec (θ + Real.pi / 2) 1
    simp only [unitVec_one, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma unitVec_add_2pi3 (θ : ℝ) :
    unitVec (θ + 2 * Real.pi / 3) = -(1 / 2 : ℝ) • unitVec θ + (Real.sqrt 3 / 2) • unitVec (θ + Real.pi / 2) := by
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  ext i; fin_cases i
  · change unitVec (θ + 2 * Real.pi / 3) 0 = -(1 / 2 : ℝ) * unitVec θ 0 + (Real.sqrt 3 / 2) * unitVec (θ + Real.pi / 2) 0
    simp only [unitVec_zero, Real.cos_add, hc, hs, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
  · change unitVec (θ + 2 * Real.pi / 3) 1 = -(1 / 2 : ℝ) * unitVec θ 1 + (Real.sqrt 3 / 2) * unitVec (θ + Real.pi / 2) 1
    simp only [unitVec_one, Real.sin_add, hc, hs, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring

private lemma unitVec_sum_rel (θ : ℝ) : unitVec θ + unitVec (θ + 2 * Real.pi / 3) = unitVec (θ + Real.pi / 3) := by
  rw [unitVec_add_pi3, unitVec_add_2pi3]; ext i; fin_cases i <;> simp <;> ring

private lemma dist_sq_rot (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    (dist x y) ^ 2 = (inner ℝ (x - y) (unitVec θ)) ^ 2 + (inner ℝ (x - y) (unitVec (θ + Real.pi / 2))) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, inner_unitVec, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hcs := Real.cos_sq_add_sin_sq θ; nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

private lemma hex_diam_lt {d : ℝ} (hd : 0 < d) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (u v : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hdist : ∀ x ∈ P, ∀ y ∈ P, (dist x y) ^ 2 = (u x - u y) ^ 2 + (v x - v y) ^ 2)
    (hmem : ∀ z ∈ P, |u z| ≤ d / 2 ∧ |1 / 2 * u z + Real.sqrt 3 / 2 * v z| ≤ d / 2 ∧
      |-(1 / 2) * u z + Real.sqrt 3 / 2 * v z| ≤ d / 2 ∧ 0 ≤ v z ∧ 0 ≤ Real.sqrt 3 / 2 * u z + 1 / 2 * v z) :
    Metric.diam P < d := by
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have box : ∀ z ∈ P, -(d / 4) ≤ u z ∧ u z ≤ d / 2 ∧ 0 ≤ v z ∧ Real.sqrt 3 * v z ≤ d := fun z hz => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hmem z hz
    have a1 := abs_le.mp h1; have a2 := abs_le.mp h2; have a3 := abs_le.mp h3
    have h6 : 0 ≤ 3 / 2 * u z + Real.sqrt 3 / 2 * v z := by have := mul_nonneg hs3_pos.le h5; nlinarith [hs3]
    exact ⟨by linarith, a1.2, h4, by linarith⟩
  have hbound : Metric.diam P ≤ Real.sqrt (43 / 48) * d := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
    obtain ⟨au₁, bu₁, av₁, bv₁⟩ := box x hx; obtain ⟨au₂, bu₂, av₂, bv₂⟩ := box y hy
    have hdu : (u x - u y) ^ 2 ≤ (3 / 4 * d) ^ 2 := by nlinarith
    have hdv : 3 * (v x - v y) ^ 2 ≤ d ^ 2 := by
      have h1 : 0 ≤ Real.sqrt 3 * v x := mul_nonneg hs3_pos.le av₁
      have h2 : 0 ≤ Real.sqrt 3 * v y := mul_nonneg hs3_pos.le av₂
      have h3 : (Real.sqrt 3 * (v x - v y)) ^ 2 ≤ d ^ 2 := by nlinarith
      rw [mul_pow, hs3] at h3; exact h3
    have hsq : (dist x y) ^ 2 ≤ (Real.sqrt (43 / 48) * d) ^ 2 := by
      rw [hdist x hx y hy, mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
    have hnn : 0 ≤ Real.sqrt (43 / 48) * d := mul_nonneg (Real.sqrt_nonneg _) hd.le
    nlinarith [dist_nonneg (x := x) (y := y)]
  have hlt : Real.sqrt (43 / 48 : ℝ) < 1 := by rw [Real.sqrt_lt' one_pos]; norm_num
  nlinarith

end BorsukPlaneHelpers

theorem solution (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hb : Bornology.IsBounded S) (hd : 0 < Metric.diam S) :
    ∃ A B C : Set (EuclideanSpace ℝ (Fin 2)), S = A ∪ B ∪ C ∧
      Metric.diam A < Metric.diam S ∧ Metric.diam B < Metric.diam S ∧
      Metric.diam C < Metric.diam S := by
  set d : ℝ := Metric.diam S
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    dsimp [d] at hd; rw [hemp, Metric.diam_empty] at hd; exact lt_irrefl _ hd
  obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  set M0 : ℝ := max M 0
  have hM0_nn : 0 ≤ M0 := le_max_right _ _
  have hnorm_le : ∀ x ∈ S, ‖x‖ ≤ M0 := fun x hx => by
    have := hM hx; rw [Metric.mem_closedBall, dist_zero_right] at this; exact this.trans (le_max_left _ _)
  let h : ℝ → ℝ := fun α => sSup ((fun x => inner ℝ x (unitVec α)) '' S)
  have hbdd : ∀ α, BddAbove ((fun x => inner ℝ x (unitVec α)) '' S) := fun α =>
    ⟨M0, by rintro _ ⟨x, hx, rfl⟩; calc inner ℝ x (unitVec α) ≤ ‖x‖ * ‖unitVec α‖ := real_inner_le_norm _ _
              _ = ‖x‖ := by rw [norm_unitVec, mul_one]
              _ ≤ M0 := hnorm_le x hx⟩
  have h_ge : ∀ α, ∀ x ∈ S, inner ℝ x (unitVec α) ≤ h α := fun α x hx => le_csSup (hbdd α) ⟨x, hx, rfl⟩
  have h_cont : Continuous h := by
    rw [Metric.continuous_iff]; intro α ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp continuous_unitVec α (ε / (M0 + 1)) (by positivity)
    refine ⟨δ, hδ, fun β hβ => ?_⟩
    have hdiff : ∀ γ₁ γ₂, h γ₁ - h γ₂ ≤ M0 * ‖unitVec γ₁ - unitVec γ₂‖ := fun γ₁ γ₂ => by
      have hle : h γ₁ ≤ h γ₂ + M0 * ‖unitVec γ₁ - unitVec γ₂‖ := by
        refine csSup_le (hSne.image _) ?_; rintro _ ⟨x, hx, rfl⟩
        have h1 : inner ℝ x (unitVec γ₁) - inner ℝ x (unitVec γ₂) ≤ M0 * ‖unitVec γ₁ - unitVec γ₂‖ := by
          rw [← inner_sub_right]
          calc inner ℝ x (unitVec γ₁ - unitVec γ₂) ≤ ‖x‖ * ‖unitVec γ₁ - unitVec γ₂‖ := real_inner_le_norm _ _
            _ ≤ M0 * ‖unitVec γ₁ - unitVec γ₂‖ := by gcongr; exact hnorm_le x hx
        linarith [h_ge γ₂ x hx]
      linarith
    have h1 := hdiff β α; have h2 := hdiff α β; rw [norm_sub_rev] at h2
    have h3 : ‖unitVec β - unitVec α‖ < ε / (M0 + 1) := by simpa [dist_eq_norm] using hball β hβ
    have h4 : M0 * ‖unitVec β - unitVec α‖ < ε := by
      calc M0 * ‖unitVec β - unitVec α‖ ≤ (M0 + 1) * ‖unitVec β - unitVec α‖ := by gcongr; linarith
        _ < (M0 + 1) * (ε / (M0 + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ ε (by linarith)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have h_width : ∀ α, h α + h (α + Real.pi) ≤ d := fun α => by
    have h1 : h α ≤ d - h (α + Real.pi) := by
      refine csSup_le (hSne.image _) ?_; rintro _ ⟨x, hx, rfl⟩
      have h2 : h (α + Real.pi) ≤ d - inner ℝ x (unitVec α) := by
        refine csSup_le (hSne.image _) ?_; rintro _ ⟨y, hy, rfl⟩
        have : inner ℝ x (unitVec α) + inner ℝ y (unitVec (α + Real.pi)) ≤ d := by
          rw [unitVec_add_pi, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
          calc inner ℝ (x - y) (unitVec α) ≤ ‖x - y‖ * ‖unitVec α‖ := real_inner_le_norm _ _
            _ = dist x y := by rw [norm_unitVec, mul_one, dist_eq_norm]
            _ ≤ d := Metric.dist_le_diam_of_mem hb hx hy
        linarith
      linarith
    linarith
  let m : ℝ → ℝ := fun α => (h α - h (α + Real.pi)) / 2
  have hm_cont : Continuous m := by fun_prop
  have hm_pi : ∀ α, m (α + Real.pi) = - m α := fun α => by
    dsimp [m, h]; rw [show α + Real.pi + Real.pi = α + 2 * Real.pi by ring, unitVec_add_two_pi]; ring
  have hm_strip : ∀ α, ∀ x ∈ S, |inner ℝ x (unitVec α) - m α| ≤ d / 2 := fun α x hx => by
    have h1 := h_ge α x hx
    have h2 : - inner ℝ x (unitVec α) ≤ h (α + Real.pi) := by have := h_ge (α + Real.pi) x hx; rwa [unitVec_add_pi, inner_neg_right] at this
    have hw := h_width α; dsimp [m]; rw [abs_le]; constructor <;> linarith
  let f : ℝ → ℝ := fun θ => m θ + m (θ + 2 * Real.pi / 3) - m (θ + Real.pi / 3)
  have hf_cont : Continuous f := by fun_prop
  have hf_opp : f (Real.pi / 3) = - f 0 := by
    dsimp [f]; rw [show Real.pi / 3 + 2 * Real.pi / 3 = 0 + Real.pi by ring,
      show Real.pi / 3 + Real.pi / 3 = 0 + 2 * Real.pi / 3 by ring,
      show (0 : ℝ) + Real.pi / 3 = Real.pi / 3 by ring, hm_pi 0]; ring
  obtain ⟨θ, _, hfθ⟩ : ∃ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 3), f θ = 0 := by
    have hle : (0 : ℝ) ≤ Real.pi / 3 := by positivity
    by_cases h0 : f 0 ≤ 0
    · exact intermediate_value_Icc hle hf_cont.continuousOn ⟨h0, by linarith⟩
    · exact intermediate_value_Icc' hle hf_cont.continuousOn ⟨by linarith, by linarith⟩
  set c : EuclideanSpace ℝ (Fin 2) :=
    (m θ) • unitVec θ + ((2 * m (θ + 2 * Real.pi / 3) + m θ) / Real.sqrt 3) • unitVec (θ + Real.pi / 2)
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hc0 : inner ℝ c (unitVec θ) = m θ := by
    dsimp [c]; rw [inner_add_left, inner_smul_left, inner_smul_left, inner_unitVec_unitVec, inner_unitVec_unitVec]; simp [Real.cos_pi_div_two]
  have hc2 : inner ℝ c (unitVec (θ + 2 * Real.pi / 3)) = m (θ + 2 * Real.pi / 3) := by
    dsimp [c]; rw [inner_add_left, inner_smul_left, inner_smul_left, inner_unitVec_unitVec, inner_unitVec_unitVec]
    have h1 : Real.cos (θ - (θ + 2 * Real.pi / 3)) = -(1 / 2 : ℝ) := by
      rw [show θ - (θ + 2 * Real.pi / 3) = -(Real.pi - Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
    have h2 : Real.cos (θ + Real.pi / 2 - (θ + 2 * Real.pi / 3)) = Real.sqrt 3 / 2 := by
      rw [show θ + Real.pi / 2 - (θ + 2 * Real.pi / 3) = -(Real.pi / 6) by ring, Real.cos_neg, Real.cos_pi_div_six]
    simp only [RCLike.conj_to_real, h1, h2]; field_simp [hs3_ne]; ring
  have hc1 : inner ℝ c (unitVec (θ + Real.pi / 3)) = m (θ + Real.pi / 3) := by
    rw [← unitVec_sum_rel θ, inner_add_right, hc0, hc2]; dsimp [f] at hfθ; linarith
  let X : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => inner ℝ (x - c) (unitVec θ)
  let Y : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => inner ℝ (x - c) (unitVec (θ + Real.pi / 2))
  have hXY_dist : ∀ x y, (dist x y) ^ 2 = (X x - X y) ^ 2 + (Y x - Y y) ^ 2 := fun x y => by
    rw [dist_sq_rot θ x y]
    have hdx : inner ℝ (x - y) (unitVec θ) = X x - X y := by dsimp [X]; rw [← inner_sub_left]; congr 1; abel
    have hdy : inner ℝ (x - y) (unitVec (θ + Real.pi / 2)) = Y x - Y y := by dsimp [Y]; rw [← inner_sub_left]; congr 1; abel
    rw [hdx, hdy]
  have hhex : ∀ x ∈ S, |X x| ≤ d / 2 ∧ |1 / 2 * X x + Real.sqrt 3 / 2 * Y x| ≤ d / 2 ∧ |-(1 / 2) * X x + Real.sqrt 3 / 2 * Y x| ≤ d / 2 := fun x hx => by
    refine ⟨by simpa [X, inner_sub_left, hc0] using hm_strip θ x hx, ?_, ?_⟩
    · have := hm_strip (θ + Real.pi / 3) x hx
      rw [← hc1, ← inner_sub_left, unitVec_add_pi3, inner_add_right, inner_smul_right, inner_smul_right] at this; exact this
    · have := hm_strip (θ + 2 * Real.pi / 3) x hx
      rw [← hc2, ← inner_sub_left, unitVec_add_2pi3, inner_add_right, inner_smul_right, inner_smul_right] at this; simpa using this
  let r0 := fun x => Y x
  let r1 := fun x => -(Real.sqrt 3 / 2) * X x - (1 / 2) * Y x
  let r2 := fun x => (Real.sqrt 3 / 2) * X x - (1 / 2) * Y x
  set A := {x ∈ S | 0 ≤ r0 x ∧ r1 x ≤ 0}
  set B := {x ∈ S | 0 ≤ r1 x ∧ r2 x ≤ 0}
  set C := {x ∈ S | 0 ≤ r2 x ∧ r0 x ≤ 0}
  refine ⟨A, B, C, ?_, ?_, ?_, ?_⟩
  · ext x; simp only [A, B, C, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hx; have hsum : r0 x + r1 x + r2 x = 0 := by dsimp [r0, r1, r2]; ring
      by_cases h0 : 0 ≤ r0 x
      · by_cases h1 : r1 x ≤ 0
        · left; left; exact ⟨hx, h0, h1⟩
        · left; right; exact ⟨hx, by linarith, by linarith⟩
      · by_cases h2 : 0 ≤ r2 x
        · right; exact ⟨hx, h2, by linarith⟩
        · left; right; exact ⟨hx, by linarith, by linarith⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  · exact hex_diam_lt hd X Y (fun x _ y _ => hXY_dist x y) fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hhex z hz.1
      have hr : r1 z ≤ 0 := hz.2.2; dsimp [r1] at hr
      exact ⟨h1, h2, h3, hz.2.1, by linarith⟩
  · exact hex_diam_lt hd (fun z => -(1 / 2) * X z + Real.sqrt 3 / 2 * Y z) (fun z => -(Real.sqrt 3 / 2) * X z - 1 / 2 * Y z)
      (fun x _ y _ => by rw [hXY_dist x y]; ring_nf; rw [hs3]; ring) fun z hz => by
        obtain ⟨h1, h2, h3⟩ := hhex z hz.1
        refine ⟨h3, ?_, ?_, hz.2.1, ?_⟩
        · rw [show 1 / 2 * (-(1 / 2) * X z + Real.sqrt 3 / 2 * Y z) + Real.sqrt 3 / 2 * (-(Real.sqrt 3 / 2) * X z - 1 / 2 * Y z) = - X z by ring_nf; rw [hs3]; ring, abs_neg]; exact h1
        · rw [show -(1 / 2) * (-(1 / 2) * X z + Real.sqrt 3 / 2 * Y z) + Real.sqrt 3 / 2 * (-(Real.sqrt 3 / 2) * X z - 1 / 2 * Y z) = -(1 / 2 * X z + Real.sqrt 3 / 2 * Y z) by ring_nf; rw [hs3]; ring, abs_neg]; exact h2
        · have : Real.sqrt 3 / 2 * (-(1 / 2) * X z + Real.sqrt 3 / 2 * Y z) + 1 / 2 * (-(Real.sqrt 3 / 2) * X z - 1 / 2 * Y z) = - r2 z := by dsimp [r2]; ring_nf; rw [hs3]; ring
          linarith [hz.2.2]
  · exact hex_diam_lt hd (fun z => -(1 / 2) * X z - Real.sqrt 3 / 2 * Y z) (fun z => Real.sqrt 3 / 2 * X z - 1 / 2 * Y z)
      (fun x _ y _ => by rw [hXY_dist x y]; ring_nf; rw [hs3]; ring) fun z hz => by
        obtain ⟨h1, h2, h3⟩ := hhex z hz.1
        refine ⟨?_, ?_, ?_, hz.2.1, ?_⟩
        · rw [show -(1 / 2) * X z - Real.sqrt 3 / 2 * Y z = -(1 / 2 * X z + Real.sqrt 3 / 2 * Y z) by ring, abs_neg]; exact h2
        · rw [show 1 / 2 * (-(1 / 2) * X z - Real.sqrt 3 / 2 * Y z) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * X z - 1 / 2 * Y z) = -(-(1 / 2) * X z + Real.sqrt 3 / 2 * Y z) by ring_nf; rw [hs3]; ring, abs_neg]; exact h3
        · rw [show -(1 / 2) * (-(1 / 2) * X z - Real.sqrt 3 / 2 * Y z) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * X z - 1 / 2 * Y z) = X z by ring_nf; rw [hs3]; ring]; exact h1
        · have : Real.sqrt 3 / 2 * (-(1 / 2) * X z - Real.sqrt 3 / 2 * Y z) + 1 / 2 * (Real.sqrt 3 / 2 * X z - 1 / 2 * Y z) = - r0 z := by dsimp [r0]; ring_nf; rw [hs3]; ring
          linarith [hz.2.2]
