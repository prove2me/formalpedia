-- Prove2me | solution 1 for BOLDSelect.Balance.bold_choice_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T15:16:47.813472+00:00
-- url     : https://prove2.me/submissions/8a819359-910d-4a72-ac73-67bc80f0feab

import Theorems.hex_21.hex_80.Thm_BOLDSelect_Balance_balanceSum_gamma
import Theorems.hex_e6.hex_89.Thm_BOLDSelect_Balance_gammaRate_gamma

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma bc_between (A B p q : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hq : 0 < q) (hqp : q < p) :
    q < (A + B) / (A / p + B / q) ∧ (A + B) / (A / p + B / q) < p := by
  have hL0 : 0 < A / p + B / q := by positivity
  constructor
  · rw [lt_div_iff₀ hL0]
    have : q * (A / p) < A := by
      rw [mul_div_assoc', div_lt_iff₀ hp]; nlinarith
    have h2 : q * (B / q) = B := by field_simp
    nlinarith
  · rw [div_lt_iff₀ hL0, mul_add]
    have h1 : p * (A / p) = A := by field_simp
    have h2 : B < p * (B / q) := by rw [mul_div_assoc', lt_div_iff₀ hq]; nlinarith
    linarith

lemma bc_G_nonneg (A B p q : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hq : 0 < q) :
    0 ≤ A * Real.log (p / ((A + B) / (A / p + B / q))) +
      B * Real.log (q / ((A + B) / (A / p + B / q))) := by
  set U := (A + B) / (A / p + B / q) with hU
  have hL0 : 0 < A / p + B / q := by positivity
  have hU0 : 0 < U := by positivity
  have hUL : U * (A / p + B / q) = A + B := by rw [hU]; field_simp
  have l1 : 1 - U / p ≤ Real.log (p / U) := by
    have := Real.log_le_sub_one_of_pos (div_pos hU0 hp)
    have e : Real.log (p / U) = - Real.log (U / p) := by rw [← Real.log_inv, inv_div]
    rw [e]; linarith
  have l2 : 1 - U / q ≤ Real.log (q / U) := by
    have := Real.log_le_sub_one_of_pos (div_pos hU0 hq)
    have e : Real.log (q / U) = - Real.log (U / q) := by rw [← Real.log_inv, inv_div]
    rw [e]; linarith
  have e : A * (1 - U / p) + B * (1 - U / q) = 0 := by
    have : A * (1 - U / p) + B * (1 - U / q) = (A + B) - U * (A / p + B / q) := by ring
    rw [this, hUL]; ring
  nlinarith [mul_le_mul_of_nonneg_left l1 hA.le, mul_le_mul_of_nonneg_left l2 hB.le]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (k : Fin M → ℝ)
    (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hN : ∀ x, 0 < N x) (hθ : ∀ x, 0 < θ x) (b : Fin M)
    (hb : argmaxSet θ = {b}) (c : Fin M) :
    let U : Fin M → ℝ := fun x => ((N b : ℝ) * k b + (N x : ℝ) * k x) /
      ((N b : ℝ) * k b / θ b + (N x : ℝ) * k x / θ x)
    BOLDChoice Fam N θ c ↔
      ((1 < ∑ x ∈ univ.erase b, k b * (U x / θ b - 1 - Real.log (U x / θ b)) /
          (k x * (U x / θ x - 1 - Real.log (U x / θ x)))) → c = b) ∧
      (¬ (1 < ∑ x ∈ univ.erase b, k b * (U x / θ b - 1 - Real.log (U x / θ b)) /
          (k x * (U x / θ x - 1 - Real.log (U x / θ x)))) →
        c ≠ b ∧ ∀ x, x ≠ b →
          (N b : ℝ) * k b * Real.log (θ b / U c) + (N c : ℝ) * k c * Real.log (θ c / U c) ≤
            (N b : ℝ) * k b * Real.log (θ b / U x) + (N x : ℝ) * k x * Real.log (θ x / U x)) := by
  intro U
  have hNpos : ∀ x, (0 : ℝ) < N x := fun x => by exact_mod_cast hN x
  have hlt : ∀ x, x ≠ b → θ x < θ b := by
    intro x hx
    have hbm : b ∈ argmaxSet θ := by rw [hb]; exact Finset.mem_singleton_self _
    unfold argmaxSet at hbm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbm
    refine lt_of_le_of_ne (hbm x) fun he => hx ?_
    have hxm : x ∈ argmaxSet θ := by
      unfold argmaxSet
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro z; rw [he]; exact hbm z
    rw [hb, Finset.mem_singleton] at hxm
    exact hxm
  have hUbt : ∀ x, x ≠ b → θ x < U x ∧ U x < θ b := fun x hx =>
    bc_between _ _ _ _ (mul_pos (hNpos b) (hk b)) (mul_pos (hNpos x) (hk x)) (hθ b) (hθ x)
      (hlt x hx)
  have hden : ∀ x, x ≠ b → 0 < k x * (U x / θ x - 1 - Real.log (U x / θ x)) := by
    intro x hx
    obtain ⟨b1, _⟩ := hUbt x hx
    have hU0 : 0 < U x := (hθ x).trans b1
    have hne1 : U x / θ x ≠ 1 := by rw [Ne, div_eq_one_iff_eq (hθ x).ne']; exact b1.ne'
    have := Real.log_lt_sub_one_of_pos (div_pos hU0 (hθ x)) hne1
    have := hk x; nlinarith
  have hnum : ∀ x, x ≠ b → 0 ≤ k b * (U x / θ b - 1 - Real.log (U x / θ b)) := by
    intro x hx
    obtain ⟨b1, _⟩ := hUbt x hx
    have hU0 : 0 < U x := (hθ x).trans b1
    have := Real.log_le_sub_one_of_pos (div_pos hU0 (hθ b))
    have := hk b; nlinarith
  have hsum := balanceSum_gamma Fam k hk hFam N θ hθ b
    (fun x _ => by have := hN b; omega) U (fun x => rfl)
  have hbal : 1 < balanceSum Fam N θ b ↔
      1 < ∑ x ∈ univ.erase b, k b * (U x / θ b - 1 - Real.log (U x / θ b)) /
          (k x * (U x / θ x - 1 - Real.log (U x / θ x))) := by
    have hterm : ∀ x ∈ univ.erase b,
        ENNReal.ofReal (k b * (U x / θ b - 1 - Real.log (U x / θ b))) /
          ENNReal.ofReal (k x * (U x / θ x - 1 - Real.log (U x / θ x))) =
        ENNReal.ofReal (k b * (U x / θ b - 1 - Real.log (U x / θ b)) /
          (k x * (U x / θ x - 1 - Real.log (U x / θ x)))) := by
      intro x hx
      rw [ENNReal.ofReal_div_of_pos (hden x (Finset.ne_of_mem_erase hx))]
    rw [hsum, Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg
      (fun x hx => div_nonneg (hnum x (Finset.ne_of_mem_erase hx))
        (hden x (Finset.ne_of_mem_erase hx)).le), ENNReal.one_lt_ofReal]
  have hgam : ∀ x, gammaRate Fam N θ b x = ENNReal.ofReal
      ((N b : ℝ) * k b * Real.log (θ b / U x) + (N x : ℝ) * k x * Real.log (θ x / U x)) :=
    fun x => gammaRate_gamma Fam k hk hFam N θ b x (hθ b) (hθ x)
      (by have := hN b; omega) (U x) rfl
  have hcmp : ∀ x y, gammaRate Fam N θ b x ≤ gammaRate Fam N θ b y ↔
      (N b : ℝ) * k b * Real.log (θ b / U x) + (N x : ℝ) * k x * Real.log (θ x / U x) ≤
        (N b : ℝ) * k b * Real.log (θ b / U y) + (N y : ℝ) * k y * Real.log (θ y / U y) := by
    intro x y
    rw [hgam, hgam, ENNReal.ofReal_le_ofReal_iff]
    have h := bc_G_nonneg ((N b : ℝ) * k b) ((N y : ℝ) * k y) (θ b) (θ y)
      (mul_pos (hNpos b) (hk b)) (mul_pos (hNpos y) (hk y)) (hθ b) (hθ y)
    have e : ((N b : ℝ) * k b + (N y : ℝ) * k y) /
        ((N b : ℝ) * k b / θ b + (N y : ℝ) * k y / θ y) = U y := rfl
    rw [e] at h
    linarith
  have hcard : (argmaxSet θ).card = 1 := by rw [hb]; rfl
  constructor
  · rintro ⟨-, h2⟩
    obtain ⟨h21, h22⟩ := h2 b hb
    refine ⟨fun h => h21 (hbal.2 h), fun h => ?_⟩
    obtain ⟨hcb, hmin⟩ := h22 (fun h' => h (hbal.1 h'))
    exact ⟨hcb, fun x hx => (hcmp c x).1 (hmin x hx)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun h => absurd hcard h, fun b' hb' => ?_⟩
    have hbb : b' = b := by
      rw [hb] at hb'
      exact (Finset.singleton_inj.1 hb').symm
    subst hbb
    refine ⟨fun h => h1 (hbal.1 h), fun h => ?_⟩
    obtain ⟨hcb, hmin⟩ := h2 (fun h' => h (hbal.2 h'))
    exact ⟨hcb, fun x hx => (hcmp c x).2 (hmin x hx)⟩


