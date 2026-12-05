-- Prove2me | solution 1 for BlockchainMarketPower.util_b
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:52:48.296388+00:00
-- url     : https://prove2.me/submissions/fcaf9220-5107-4dae-a178-f10f0aca7e3e

import Mathlib
import Definitions.hex_a0.hex_9f.Def_BlockchainMarketPower_Model

namespace BMPUtilAux
open BlockchainMarketPower

lemma expect_all {N : ℕ} (θ : ℝ) (S : Finset (Fin N)) :
    bernoulliExpect θ (fun b => if ∀ i ∈ S, b i = true then (1:ℝ) else 0) = θ ^ S.card := by
  unfold bernoulliExpect bernoulliWeight
  have h : ∀ b : Fin N → Bool,
      (∏ j, if b j then θ else 1 - θ) * (if ∀ i ∈ S, b i = true then (1:ℝ) else 0)
        = ∏ j, ((if b j then θ else 1 - θ) * (if j ∈ S then (if b j then 1 else 0) else 1)) := by
    intro b
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_boole]
    congr 1; split_ifs <;> rfl
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (j : Fin N) (v : Bool) =>
    (if v then θ else 1 - θ) * (if j ∈ S then (if v then (1:ℝ) else 0) else 1))]
  have h2 : ∀ j : Fin N, (∑ v : Bool, (if v then θ else 1 - θ) *
      (if j ∈ S then (if v then (1:ℝ) else 0) else 1)) = if j ∈ S then θ else 1 := by
    intro j; split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma expect_smul {N : ℕ} (θ c : ℝ) (X : (Fin N → Bool) → ℝ) :
    bernoulliExpect θ (fun b => c * X b) = c * bernoulliExpect θ X := by
  unfold bernoulliExpect; rw [Finset.mul_sum]; congr 1; ext b; ring

lemma expect_zero {N : ℕ} (θ : ℝ) : bernoulliExpect θ (fun _ : Fin N → Bool => (0:ℝ)) = 0 := by
  simp [bernoulliExpect]

lemma mv_zero {N : ℕ} (γ θ : ℝ) : meanVariance γ θ (fun _ : Fin N → Bool => (0:ℝ)) = 0 := by
  simp [meanVariance, bernoulliVar, bernoulliExpect]

lemma sqrt_sq_of {s : ℝ} (hs : 0 ≤ s) : Real.sqrt (s ^ 2) = s := Real.sqrt_sq hs

/-- At a symmetric effort with best-response slope `A ∈ [0, 1]`, `√e = A`. -/
lemma theta_eq (r : Regime) (n : ℕ) (Ψ e A : ℝ) (h : IsSymEffort r n Ψ e)
    (hA : ∀ e', supplierProfit r n Ψ e' e = Real.sqrt e' * A - e' / 2)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) : Real.sqrt e = A := by
  obtain ⟨⟨he0, he1⟩, hmax⟩ := h
  have := hmax (A ^ 2) ⟨by positivity, by nlinarith⟩
  rw [hA, hA, sqrt_sq_of hA0] at this
  have hs : Real.sqrt e ^ 2 = e := Real.sq_sqrt he0
  nlinarith [sq_nonneg (Real.sqrt e - A)]

lemma profit_b (n : ℕ) (Ψ e' e : ℝ) :
    supplierProfit .B n Ψ e' e = Real.sqrt e' * Ψ - e' / 2 := by
  simp [supplierProfit, noRecallProb, rho]

/-- Demand is `1/2` up to the price `2a - 1` and `0` above it. -/
lemma demandAt_eq (v₀ a P : ℝ) (q : Bool) (ha : 1 / 2 < a) (hP : 0 ≤ P) :
    demandAt v₀ a q P = 1 / 2 * (if P ≤ 2 * a - 1 then 1 else 0) := by
  have hce : ∀ t sig : Bool, condExpectedValue v₀ a t sig =
      if sig = t then v₀ + (2 * a - 1) else v₀ + (1 - 2 * a) := by
    intro t sig
    unfold condExpectedValue jointWeight signalLaw consumerValue
    cases t <;> cases sig <;> simp <;> ring
  unfold demandAt
  simp only [hce]
  cases q <;> simp [signalLaw] <;> split_ifs <;> linarith

lemma theta_mem (e : ℝ) (he : e ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ Real.sqrt e ∧ Real.sqrt e ≤ 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr he.2⟩

lemma one_sub_rho (e : ℝ) : 1 - rho e = Real.sqrt e := by simp [rho]

lemma util_of_not_accepts {N : ℕ} (p : Params N) (σ : Strategy N) (r : Regime) (q : Bool)
    (x : Order N) (h : ¬ Accepts r x.Ξ.card x.Ψ (σ.effortAt r x)) : p.util σ r q x = 0 := by
  unfold Params.util Strategy.accepted
  simp only [h, if_false]
  have : p.profit r q x ∅ = fun _ => 0 := by ext b; simp [Params.profit]
  rw [this, mv_zero]

lemma util_of_empty {N : ℕ} (p : Params N) (σ : Strategy N) (r : Regime) (q : Bool)
    (x : Order N) (h : x.Ξ = ∅) : p.util σ r q x = 0 := by
  unfold Params.util Strategy.accepted
  have : ∀ Γ, Γ ⊆ x.Ξ → p.profit r q x Γ = fun _ => 0 := by
    intro Γ hΓ; rw [h, Finset.subset_empty] at hΓ; subst hΓ; ext b; simp [Params.profit]
  split_ifs
  · rw [this _ subset_rfl, mv_zero]
  · rw [this _ (Finset.empty_subset _), mv_zero]

lemma expect_sum {N : ℕ} (θ : ℝ) {ι : Type*} (S : Finset ι) (g : ι → (Fin N → Bool) → ℝ) :
    bernoulliExpect θ (fun b => ∑ j ∈ S, g j b) = ∑ j ∈ S, bernoulliExpect θ (g j) := by
  unfold bernoulliExpect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma expect_one {N : ℕ} (θ : ℝ) (j : Fin N) :
    bernoulliExpect θ (fun b => if b j = true then (1:ℝ) else 0) = θ := by
  have := expect_all θ {j}
  simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at this
  exact this

lemma expect_two {N : ℕ} (θ : ℝ) (j l : Fin N) :
    bernoulliExpect θ (fun b => (if b j = true then (1:ℝ) else 0) * (if b l = true then 1 else 0))
      = if j = l then θ else θ ^ 2 := by
  have h := expect_all θ {j, l}
  have hfun : (fun b : Fin N → Bool => (if b j = true then (1:ℝ) else 0) * (if b l = true then 1 else 0))
      = fun b => if ∀ i ∈ ({j, l} : Finset (Fin N)), b i = true then (1:ℝ) else 0 := by
    ext b; simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    split_ifs <;> simp_all
  rw [hfun, h]
  split_ifs with hjl
  · subst hjl; simp
  · rw [Finset.card_pair hjl]

/-- Mean-variance of `Σ_{j ∈ S} c · I(b j)`. -/
lemma mv_sum {N : ℕ} (γ θ c : ℝ) (S : Finset (Fin N)) :
    meanVariance γ θ (fun b => ∑ j ∈ S, c * (if b j = true then (1:ℝ) else 0)) =
      S.card * c * θ - γ / 2 * (c ^ 2 * S.card * (S.card * θ ^ 2 + θ - θ ^ 2)
        - (S.card * c * θ) ^ 2) := by
  unfold meanVariance bernoulliVar
  have hsq : (fun b : Fin N → Bool => (∑ j ∈ S, c * (if b j = true then (1:ℝ) else 0)) ^ 2) =
      fun b => ∑ j ∈ S, ∑ l ∈ S, c ^ 2 *
        ((if b j = true then (1:ℝ) else 0) * (if b l = true then 1 else 0)) := by
    ext b; rw [sq, Finset.sum_mul_sum]; congr 1; ext j; congr 1; ext l; ring
  rw [hsq, expect_sum]
  simp_rw [expect_sum, expect_smul, expect_two, expect_one]
  have hin : ∀ j ∈ S, ∑ l ∈ S, c ^ 2 * (if j = l then θ else θ ^ 2) =
      c ^ 2 * (S.card * θ ^ 2 + θ - θ ^ 2) := by
    intro j hj
    have : ∀ l, (if j = l then θ else θ ^ 2) = θ ^ 2 + (if j = l then θ - θ ^ 2 else 0) := by
      intro l; split_ifs <;> ring
    simp_rw [this, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, if_pos hj,
      Finset.sum_const, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl hin]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

/-- Utility with blockchain when the order is accepted. -/
lemma util_b_acc {N : ℕ} (p : Params N) (σ : Strategy N) (q : Bool) (x : Order N)
    (h : Accepts .B x.Ξ.card x.Ψ (σ.effortAt .B x)) :
    p.util σ .B q x =
      x.Ξ.card * ((x.P - x.Ψ) * (p.demand .B q x.P / x.Ξ.card)) * Real.sqrt (σ.effortAt .B x)
        - p.γ / 2 * (((x.P - x.Ψ) * (p.demand .B q x.P / x.Ξ.card)) ^ 2 * x.Ξ.card *
            (x.Ξ.card * Real.sqrt (σ.effortAt .B x) ^ 2 + Real.sqrt (σ.effortAt .B x)
              - Real.sqrt (σ.effortAt .B x) ^ 2)
          - (x.Ξ.card * ((x.P - x.Ψ) * (p.demand .B q x.P / x.Ξ.card)) *
              Real.sqrt (σ.effortAt .B x)) ^ 2) := by
  unfold Params.util Strategy.accepted
  rw [if_pos h, one_sub_rho]
  have : p.profit .B q x x.Ξ = fun b => ∑ j ∈ x.Ξ, ((x.P - x.Ψ) * (p.demand .B q x.P / x.Ξ.card)) *
      (if b j = true then (1:ℝ) else 0) := by
    ext b; simp only [Params.profit, noRecall]
  rw [this, mv_sum]

end BMPUtilAux

open BlockchainMarketPower BMPUtilAux

theorem solution {N : ℕ} (p : Params N) (σ : Strategy N) (hσ : σ.SuppliersRespond) (q : Bool)
    (x : Order N) (hx : x.Valid) :
    (x.Ξ.Nonempty ∧ 0 < x.Ψ ∧ x.Ψ < x.P ∧ x.P ≤ 2 * (p.α + p.δ * (1 - p.α)) - 1 →
        p.util σ .B q x = f x.P x.Ψ (p.γ / (x.Ξ.card : ℝ))) ∧
      (¬ (x.Ξ.Nonempty ∧ 0 < x.Ψ ∧ x.Ψ < x.P ∧ x.P ≤ 2 * (p.α + p.δ * (1 - p.α)) - 1) →
        p.util σ .B q x ≤ 0) := by
  have ha0 : 1 / 2 < p.α + p.δ * (1 - p.α) := by
    nlinarith [p.half_lt_α, p.α_lt_one, p.δ_pos]
  have ha1 : p.α + p.δ * (1 - p.α) ≤ 1 := by
    nlinarith [p.α_lt_one, p.δ_le_one]
  have hdem : p.demand .B q x.P =
      1 / 2 * (if x.P ≤ 2 * (p.α + p.δ * (1 - p.α)) - 1 then 1 else 0) :=
    demandAt_eq _ _ _ _ ha0 hx.1
  have hγ := p.γ_pos
  set e := σ.effortAt .B x with he_def
  have hsym : x.Ξ.Nonempty → IsSymEffort .B x.Ξ.card x.Ψ e := fun hne =>
    hσ .B x.P x.Ψ x.Ξ hx.1 hx.2 hne
  constructor
  · rintro ⟨hne, hΨ0, hΨP, hP⟩
    have hs := hsym hne
    have hθ := theta_eq .B _ x.Ψ e x.Ψ hs (fun e' => profit_b _ _ _ _) hΨ0.le (by linarith)
    have he : e = x.Ψ ^ 2 := by rw [← hθ, Real.sq_sqrt hs.1.1]
    have hacc : Accepts .B x.Ξ.card x.Ψ e := by
      unfold Accepts; rw [profit_b, hθ, he]; nlinarith
    have hk : (x.Ξ.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
    rw [util_b_acc p σ q x hacc, hdem, if_pos hP, ← he_def, hθ]
    unfold f; field_simp; ring
  · intro hnot
    by_cases hne : x.Ξ.Nonempty
    swap
    · rw [util_of_empty p σ .B q x (Finset.not_nonempty_iff_eq_empty.mp hne)]
    by_cases hacc : Accepts .B x.Ξ.card x.Ψ e
    swap
    · rw [util_of_not_accepts p σ .B q x hacc]
    have hs := hsym hne
    obtain ⟨hθ0, hθ1⟩ := theta_mem e hs.1
    have hk : (0:ℝ) < x.Ξ.card := by exact_mod_cast hne.card_pos
    have hc : (x.P - x.Ψ) * (p.demand .B q x.P / x.Ξ.card) ≤ 0 := by
      rw [hdem]
      by_cases hP : x.P ≤ 2 * (p.α + p.δ * (1 - p.α)) - 1
      swap
      · simp [hP]
      rw [if_pos hP]
      by_cases hΨP : x.Ψ < x.P
      swap
      · apply mul_nonpos_of_nonpos_of_nonneg (by linarith); positivity
      exfalso
      rcases eq_or_lt_of_le hx.2 with hΨ0 | hΨ0
      · unfold Accepts at hacc; rw [profit_b, ← hΨ0] at hacc
        nlinarith [hs.1.1]
      exact hnot ⟨hne, hΨ0, hΨP, hP⟩
    rw [util_b_acc p σ q x hacc, ← he_def]
    set c := (x.P - x.Ψ) * (p.demand .B q x.P / x.Ξ.card)
    set θ := Real.sqrt e
    set k := (x.Ξ.card : ℝ)
    have hv : c ^ 2 * k * (k * θ ^ 2 + θ - θ ^ 2) - (k * c * θ) ^ 2 = c ^ 2 * k * (θ * (1 - θ)) := by
      ring
    rw [hv]
    have h1 : 0 ≤ c ^ 2 * k * (θ * (1 - θ)) := by
      apply mul_nonneg (mul_nonneg (sq_nonneg _) hk.le); nlinarith
    have h2 : k * c * θ ≤ 0 := by
      have : k * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le hc
      nlinarith
    nlinarith [mul_nonneg hγ.le h1]
