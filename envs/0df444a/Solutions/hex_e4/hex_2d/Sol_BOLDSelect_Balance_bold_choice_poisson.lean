-- Prove2me | solution 1 for BOLDSelect.Balance.bold_choice_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T15:21:27.109706+00:00
-- url     : https://prove2.me/submissions/b2ce1382-88a0-4b4a-a077-37fe83e9e335

import Theorems.hex_b5.hex_e2.Thm_BOLDSelect_Balance_balanceSum_poisson
import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma pq_psi_nonneg (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) : 0 ≤ v * Real.log (v / θ) - v + θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hv)
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) ≤ v * (θ / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma pq_psi_pos (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) (hne : v ≠ θ) :
    0 < v * Real.log (v / θ) - v + θ := by
  have hne1 : θ / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hθ hv) hne1
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) < v * (θ / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma pq_between (A B l1 l2 U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < l1) (h2 : 0 < l2)
    (hlt : l2 < l1) (hU : U = Real.exp ((A * Real.log l1 + B * Real.log l2) / (A + B))) :
    l2 < U ∧ U < l1 := by
  have hlog := Real.log_lt_log h2 hlt
  rw [hU]
  constructor
  · have : Real.log l2 < (A * Real.log l1 + B * Real.log l2) / (A + B) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    exact (Real.exp_log h2).symm.trans_lt (Real.exp_lt_exp.2 this)
  · have : (A * Real.log l1 + B * Real.log l2) / (A + B) < Real.log l1 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    exact (Real.exp_lt_exp.2 this).trans_eq (Real.exp_log h1)

lemma bc2_G_nonneg (A B p q U : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p) (hq : 0 < q)
    (hU : U = Real.exp ((A * Real.log p + B * Real.log q) / (A + B))) :
    0 ≤ A * p + B * q - (A + B) * U := by
  have hU0 : 0 < U := by rw [hU]; exact Real.exp_pos _
  have h1 := pq_psi_nonneg U p hU0 hp
  have h2 := pq_psi_nonneg U q hU0 hq
  have key : A * Real.log (U / p) + B * Real.log (U / q) = 0 := by
    rw [Real.log_div hU0.ne' hp.ne', Real.log_div hU0.ne' hq.ne', hU, Real.log_exp]
    have : A + B ≠ 0 := by linarith
    field_simp; ring
  have e : A * (U * Real.log (U / p) - U + p) + B * (U * Real.log (U / q) - U + q) =
      A * p + B * q - (A + B) * U := by linear_combination U * key
  nlinarith [mul_nonneg hA.le h1, mul_nonneg hB.le h2]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (hN : ∀ x, 0 < N x) (hθ : ∀ x, 0 < θ x) (b : Fin M)
    (hb : argmaxSet θ = {b}) (c : Fin M) :
    let U : Fin M → ℝ := fun x => Real.exp (((N b : ℝ) * Real.log (θ b) +
      (N x : ℝ) * Real.log (θ x)) / ((N b : ℝ) + (N x : ℝ)))
    BOLDChoice Fam N θ c ↔
      ((1 < ∑ x ∈ univ.erase b, (U x * Real.log (U x / θ b) - U x + θ b) /
          (U x * Real.log (U x / θ x) - U x + θ x)) → c = b) ∧
      (¬ (1 < ∑ x ∈ univ.erase b, (U x * Real.log (U x / θ b) - U x + θ b) /
          (U x * Real.log (U x / θ x) - U x + θ x)) →
        c ≠ b ∧ ∀ x, x ≠ b →
          (N b : ℝ) * θ b + (N c : ℝ) * θ c - ((N b : ℝ) + (N c : ℝ)) * U c ≤
            (N b : ℝ) * θ b + (N x : ℝ) * θ x - ((N b : ℝ) + (N x : ℝ)) * U x) := by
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
    pq_between _ _ _ _ _ (hNpos b) (hNpos x) (hθ b) (hθ x) (hlt x hx) rfl
  have hden : ∀ x, x ≠ b → 0 < U x * Real.log (U x / θ x) - U x + θ x := fun x hx =>
    pq_psi_pos _ _ ((hθ x).trans (hUbt x hx).1) (hθ x) (hUbt x hx).1.ne'
  have hnum : ∀ x, x ≠ b → 0 ≤ U x * Real.log (U x / θ b) - U x + θ b := fun x hx =>
    pq_psi_nonneg _ _ ((hθ x).trans (hUbt x hx).1) (hθ b)
  have hsum := balanceSum_poisson Fam hFam N θ hθ b
    (fun x _ => by have := hN b; omega) U (fun x => rfl)
  have hbal : 1 < balanceSum Fam N θ b ↔
      1 < ∑ x ∈ univ.erase b, (U x * Real.log (U x / θ b) - U x + θ b) /
          (U x * Real.log (U x / θ x) - U x + θ x) := by
    have hterm : ∀ x ∈ univ.erase b,
        ENNReal.ofReal (U x * Real.log (U x / θ b) - U x + θ b) /
          ENNReal.ofReal (U x * Real.log (U x / θ x) - U x + θ x) =
        ENNReal.ofReal ((U x * Real.log (U x / θ b) - U x + θ b) /
          (U x * Real.log (U x / θ x) - U x + θ x)) := by
      intro x hx
      rw [ENNReal.ofReal_div_of_pos (hden x (Finset.ne_of_mem_erase hx))]
    rw [hsum, Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg
      (fun x hx => div_nonneg (hnum x (Finset.ne_of_mem_erase hx))
        (hden x (Finset.ne_of_mem_erase hx)).le), ENNReal.one_lt_ofReal]
  have hgam : ∀ x, gammaRate Fam N θ b x = ENNReal.ofReal
      ((N b : ℝ) * θ b + (N x : ℝ) * θ x - ((N b : ℝ) + (N x : ℝ)) * U x) :=
    fun x => (gammaRate_poisson Fam hFam N θ b x (hθ b) (hθ x)
      (by have := hN b; omega) (U x) rfl).2
  have hcmp : ∀ x y, gammaRate Fam N θ b x ≤ gammaRate Fam N θ b y ↔
      (N b : ℝ) * θ b + (N x : ℝ) * θ x - ((N b : ℝ) + (N x : ℝ)) * U x ≤
        (N b : ℝ) * θ b + (N y : ℝ) * θ y - ((N b : ℝ) + (N y : ℝ)) * U y := by
    intro x y
    rw [hgam, hgam, ENNReal.ofReal_le_ofReal_iff
      (bc2_G_nonneg _ _ _ _ _ (hNpos b) (hNpos y) (hθ b) (hθ y) rfl)]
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


