-- Prove2me | solution 1 for BlockchainMarketPower.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:10:51.092168+00:00
-- url     : https://prove2.me/submissions/dd5947d4-39ad-4f95-bcee-f3b0f8bac32d

import Mathlib
import Definitions.hex_a0.hex_9f.Def_BlockchainMarketPower_Model

/-! Proposition 3.1 (Iyengar–Saleh–Sethuraman–Wang, SSRN 3950580). Existence: suppliers play the
printed effort (a symmetric effort by `accepts_nb` and the concave best response with blockchain), the
orders are `({j0}, P⋆_NB, Ψ⋆_NB)` and `(univ, P⋆_B, Ψ⋆_B)` with `Ψ⋆` from `psi_star`, optimal by
`proposition_3_1_manufacturer`, whose utilities give `Ω`; adoption is `χ ≤ Ω`. Every equilibrium:
the manufacturer proposition pins `P` and makes `Ψ` an interior root, which is unique by `psi_star`. -/

section

namespace BMPUtilNB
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

/-- Mean-variance of `c` times the indicator that all of `S` are good. -/
lemma mv_all {N : ℕ} (γ θ c : ℝ) (S : Finset (Fin N)) :
    meanVariance γ θ (fun b => c * (if ∀ i ∈ S, b i = true then (1:ℝ) else 0)) =
      c * θ ^ S.card - γ / 2 * (c ^ 2 * θ ^ S.card - (c * θ ^ S.card) ^ 2) := by
  unfold meanVariance bernoulliVar
  have hsq : (fun b : Fin N → Bool => (c * (if ∀ i ∈ S, b i = true then (1:ℝ) else 0)) ^ 2) =
      fun b => c ^ 2 * (if ∀ i ∈ S, b i = true then (1:ℝ) else 0) := by
    ext b; split_ifs <;> ring
  rw [hsq, expect_smul, expect_smul, expect_all]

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

lemma profit_nb (n : ℕ) (Ψ e' e : ℝ) :
    supplierProfit .NB n Ψ e' e = Real.sqrt e' * (Real.sqrt e ^ (n - 1) * Ψ) - e' / 2 := by
  simp [supplierProfit, noRecallProb, rho]; ring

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

/-- Utility without blockchain when the order is accepted. -/
lemma util_nb_acc {N : ℕ} (p : Params N) (σ : Strategy N) (q : Bool) (x : Order N)
    (h : Accepts .NB x.Ξ.card x.Ψ (σ.effortAt .NB x)) (hne : x.Ξ.Nonempty) :
    p.util σ .NB q x =
      (x.P - x.Ψ) * p.demand .NB q x.P * Real.sqrt (σ.effortAt .NB x) ^ x.Ξ.card
        - p.γ / 2 * (((x.P - x.Ψ) * p.demand .NB q x.P) ^ 2 *
            Real.sqrt (σ.effortAt .NB x) ^ x.Ξ.card
          - ((x.P - x.Ψ) * p.demand .NB q x.P * Real.sqrt (σ.effortAt .NB x) ^ x.Ξ.card) ^ 2) := by
  unfold Params.util Strategy.accepted
  rw [if_pos h, one_sub_rho]
  have hk : (x.Ξ.card : ℝ) ≠ 0 := by exact_mod_cast hne.card_pos.ne'
  have : p.profit .NB q x x.Ξ = fun b => ((x.P - x.Ψ) * p.demand .NB q x.P) *
      (if ∀ i ∈ x.Ξ, b i = true then (1:ℝ) else 0) := by
    ext b
    simp only [Params.profit, noRecall, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [this, mv_all]

end BMPUtilNB

open BlockchainMarketPower BMPUtilNB

theorem bmp_util_nb {N : ℕ} (p : Params N) (σ : Strategy N) (hσ : σ.SuppliersRespond) (q : Bool)
    (x : Order N) (hx : x.Valid) :
    (x.Ξ.card = 1 ∧ 0 < x.Ψ ∧ x.Ψ < x.P ∧ x.P ≤ 2 * p.α - 1 →
        p.util σ .NB q x = f x.P x.Ψ p.γ) ∧
      (¬ (x.Ξ.card = 1 ∧ 0 < x.Ψ ∧ x.Ψ < x.P ∧ x.P ≤ 2 * p.α - 1) →
        p.util σ .NB q x ≤ 0) := by
  have hdem : p.demand .NB q x.P = 1 / 2 * (if x.P ≤ 2 * p.α - 1 then 1 else 0) :=
    demandAt_eq _ _ _ _ p.half_lt_α hx.1
  have hα1 := p.α_lt_one
  have hγ := p.γ_pos
  set e := σ.effortAt .NB x with he_def
  have hsym : x.Ξ.Nonempty → IsSymEffort .NB x.Ξ.card x.Ψ e := fun hne =>
    hσ .NB x.P x.Ψ x.Ξ hx.1 hx.2 hne
  constructor
  · rintro ⟨hk, hΨ0, hΨP, hP⟩
    have hne : x.Ξ.Nonempty := Finset.card_pos.mp (by omega)
    have hs := hsym hne
    have hθ := theta_eq .NB _ x.Ψ e (Real.sqrt e ^ (x.Ξ.card - 1) * x.Ψ) hs
      (fun e' => profit_nb _ _ _ _) (by rw [hk]; simp; linarith) (by rw [hk]; simp; linarith)
    rw [hk] at hθ; simp at hθ
    have he : e = x.Ψ ^ 2 := by rw [← hθ, Real.sq_sqrt hs.1.1]
    have hacc : Accepts .NB x.Ξ.card x.Ψ e := by
      unfold Accepts; rw [profit_nb, hk, hθ, he]; simp; nlinarith
    rw [util_nb_acc p σ q x hacc hne, hdem, if_pos hP, ← he_def, hθ, hk]
    unfold f; ring
  · intro hnot
    by_cases hne : x.Ξ.Nonempty
    swap
    · rw [util_of_empty p σ .NB q x (Finset.not_nonempty_iff_eq_empty.mp hne)]
    by_cases hacc : Accepts .NB x.Ξ.card x.Ψ e
    swap
    · rw [util_of_not_accepts p σ .NB q x hacc]
    have hs := hsym hne
    obtain ⟨hθ0, hθ1⟩ := theta_mem e hs.1
    have hc : (x.P - x.Ψ) * p.demand .NB q x.P ≤ 0 := by
      rw [hdem]
      by_cases hP : x.P ≤ 2 * p.α - 1
      swap
      · simp [hP]
      rw [if_pos hP]
      by_cases hΨP : x.Ψ < x.P
      swap
      · nlinarith
      exfalso
      have hΨ1 : x.Ψ < 1 := by linarith
      rcases eq_or_lt_of_le hx.2 with hΨ0 | hΨ0
      · unfold Accepts at hacc; rw [profit_nb, ← hΨ0] at hacc
        nlinarith [hs.1.1]
      have hk1 : x.Ξ.card ≠ 1 := fun hk => hnot ⟨hk, hΨ0, hΨP, hP⟩
      have hk2 : 2 ≤ x.Ξ.card := by have := hne.card_pos; omega
      have hpow : Real.sqrt e ^ (x.Ξ.card - 1) = Real.sqrt e * Real.sqrt e ^ (x.Ξ.card - 2) := by
        rw [← pow_succ']; congr 1; omega
      have hp2 : Real.sqrt e ^ (x.Ξ.card - 2) ≤ 1 := pow_le_one₀ hθ0 hθ1
      have hp2' : 0 ≤ Real.sqrt e ^ (x.Ξ.card - 2) := pow_nonneg hθ0 _
      have hA1 : Real.sqrt e ^ (x.Ξ.card - 1) * x.Ψ ≤ 1 := by
        rw [hpow]; nlinarith [mul_le_one₀ hθ1 hp2' hp2]
      have hθ := theta_eq .NB _ x.Ψ e (Real.sqrt e ^ (x.Ξ.card - 1) * x.Ψ) hs
        (fun e' => profit_nb _ _ _ _) (by positivity) hA1
      unfold Accepts at hacc; rw [profit_nb, ← hθ] at hacc
      have hee := Real.mul_self_sqrt hs.1.1
      rw [hpow] at hθ
      have hpos : 0 < Real.sqrt e := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hp2 hpos.le]
    rw [util_nb_acc p σ q x hacc hne, ← he_def]
    have hπ0 : 0 ≤ Real.sqrt e ^ x.Ξ.card := pow_nonneg hθ0 _
    have hπ1 : Real.sqrt e ^ x.Ξ.card ≤ 1 := pow_le_one₀ hθ0 hθ1
    set c := (x.P - x.Ψ) * p.demand .NB q x.P
    set π := Real.sqrt e ^ x.Ξ.card
    have : 0 ≤ c ^ 2 * π - (c * π) ^ 2 := by
      have : c ^ 2 * π - (c * π) ^ 2 = c ^ 2 * (π * (1 - π)) := by ring
      rw [this]; apply mul_nonneg (sq_nonneg _); nlinarith
    nlinarith [mul_nonneg (le_of_lt hγ) this]
end

section

namespace BMPUtilB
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

end BMPUtilB

open BlockchainMarketPower BMPUtilB

theorem bmp_util_b {N : ℕ} (p : Params N) (σ : Strategy N) (hσ : σ.SuppliersRespond) (q : Bool)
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
end

section

open BlockchainMarketPower

theorem bmp_fsc_aux (P γ' : ℝ) (hγ₀ : 0 < γ') (hγ₁ : γ' < 1) (hP₀ : 0 < P) (hP₁ : P ≤ 1) :
    (∀ Ψ : ℝ, deriv (deriv (fun ψ => f P ψ γ')) Ψ =
        -1 + γ' / 4 * (6 * Ψ ^ 2 - (6 * P + 3) * Ψ + (P + 2) * P)) ∧
      (∀ Ψ ∈ Set.Icc 0 P,
        -1 + γ' / 4 * (6 * Ψ ^ 2 - (6 * P + 3) * Ψ + (P + 2) * P) ≤ -1 + 3 * γ' / 4) ∧
      -1 + 3 * γ' / 4 < 0 ∧
      StrictConcaveOn ℝ (Set.Icc 0 P) (fun Ψ => f P Ψ γ') := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun ψ => f P ψ γ')
      (-P ^ 2 * γ' / 8 + P / 2 + γ' / 2 * x ^ 3 + (-3 * P * γ' / 4 - 3 * γ' / 8) * x ^ 2
        + (P ^ 2 * γ' / 4 + P * γ' / 2 - 1) * x) x := by
    intro x
    have h : (fun ψ => f P ψ γ') = fun ψ => 1 / 2 * (P - ψ) * ψ - γ' / 8 * (P - ψ) ^ 2 * ψ * (1 - ψ) :=
      rfl
    rw [h]
    have := ((((hasDerivAt_const x (1 / 2 : ℝ)).mul ((hasDerivAt_const x P).sub (hasDerivAt_id x))).mul
      (hasDerivAt_id x)).sub ((((hasDerivAt_const x (γ' / 8)).mul
        (((hasDerivAt_const x P).sub (hasDerivAt_id x)).pow 2)).mul (hasDerivAt_id x)).mul
          ((hasDerivAt_const x 1).sub (hasDerivAt_id x))))
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    push_cast
    ring
  have hd1 : deriv (fun ψ => f P ψ γ') = fun x =>
      -P ^ 2 * γ' / 8 + P / 2 + γ' / 2 * x ^ 3 + (-3 * P * γ' / 4 - 3 * γ' / 8) * x ^ 2
        + (P ^ 2 * γ' / 4 + P * γ' / 2 - 1) * x := by
    funext x; exact (h1 x).deriv
  have h2 : ∀ x : ℝ, deriv (deriv (fun ψ => f P ψ γ')) x =
      -1 + γ' / 4 * (6 * x ^ 2 - (6 * P + 3) * x + (P + 2) * P) := by
    intro x
    rw [hd1]
    have := ((((hasDerivAt_pow 3 x).const_mul (γ' / 2)).const_add (-P ^ 2 * γ' / 8 + P / 2)).add
      ((hasDerivAt_pow 2 x).const_mul (-3 * P * γ' / 4 - 3 * γ' / 8))).add
      ((hasDerivAt_id' x).const_mul (P ^ 2 * γ' / 4 + P * γ' / 2 - 1))
    refine this.deriv.trans ?_
    push_cast
    ring
  have hb : ∀ Ψ ∈ Set.Icc 0 P,
      -1 + γ' / 4 * (6 * Ψ ^ 2 - (6 * P + 3) * Ψ + (P + 2) * P) ≤ -1 + 3 * γ' / 4 := by
    rintro Ψ ⟨h0, hP⟩
    have hq : 6 * Ψ ^ 2 - (6 * P + 3) * Ψ + (P + 2) * P ≤ 3 := by nlinarith
    nlinarith
  have hneg : -1 + 3 * γ' / 4 < 0 := by linarith
  refine ⟨h2, hb, hneg, ?_⟩
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 P)
  · exact (continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [h2 x]
    linarith [hb x (Set.Ioo_subset_Icc_self hx)]

theorem bmp_psi_star (γ P : ℝ) (n : ℕ) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hn : 1 ≤ n) (hP₀ : 0 < P)
    (hP₁ : P ≤ 1) :
    (∀ Ψ : ℝ, HasDerivAt (fun ψ => f P ψ (γ / (n : ℝ))) (Lam γ Ψ P n) Ψ) ∧
      ∃ Ψs ∈ Set.Ioo 0 P,
        0 < f P Ψs (γ / (n : ℝ)) ∧
        (∀ Ψ ∈ Set.Icc 0 P, Ψ ≠ Ψs → f P Ψ (γ / (n : ℝ)) < f P Ψs (γ / (n : ℝ))) ∧
        ∀ Ψ ∈ Set.Ioo 0 P, Lam γ Ψ P n = 0 ↔ Ψ = Ψs := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hg0 : 0 < γ / (n : ℝ) := div_pos hγ₀ (by linarith)
  have hg1 : γ / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hL : ∀ Ψ : ℝ, HasDerivAt (fun ψ => f P ψ (γ / (n : ℝ))) (Lam γ Ψ P n) Ψ := by
    intro x
    have := ((((hasDerivAt_const x (1 / 2 : ℝ)).mul ((hasDerivAt_const x P).sub (hasDerivAt_id x))).mul
      (hasDerivAt_id x)).sub ((((hasDerivAt_const x (γ / (n : ℝ) / 8)).mul
        (((hasDerivAt_const x P).sub (hasDerivAt_id x)).pow 2)).mul (hasDerivAt_id x)).mul
          ((hasDerivAt_const x 1).sub (hasDerivAt_id x))))
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    unfold Lam
    push_cast
    field_simp
    ring
  obtain ⟨h2, hb, -, -⟩ := bmp_fsc_aux P (γ / (n : ℝ)) hg0 hg1 hP₀ hP₁
  have hdL : deriv (fun ψ => f P ψ (γ / (n : ℝ))) = fun x => Lam γ x P n :=
    funext fun x => (hL x).deriv
  have hanti : StrictAntiOn (fun x => Lam γ x P n) (Set.Icc 0 P) := by
    rw [← hdL]
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 P)
    · rw [hdL]; unfold Lam; fun_prop
    · intro x hx
      rw [interior_Icc] at hx
      rw [h2 x]
      linarith [hb x (Set.Ioo_subset_Icc_self hx)]
  have hcont : Continuous (fun ψ => f P ψ (γ / (n : ℝ))) :=
    continuous_iff_continuousAt.2 fun x => (hL x).continuousAt
  obtain ⟨Ψs, hΨs, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hP₀.le) hcont.continuousOn
  have hpos : ∀ Ψ ∈ Set.Ioo 0 P, 0 < f P Ψ (γ / (n : ℝ)) := by
    rintro x ⟨h0, h1⟩
    have e : f P x (γ / (n : ℝ)) =
        (P - x) * x * (1 / 2 - γ / (n : ℝ) / 8 * ((P - x) * (1 - x))) := by unfold f; ring
    rw [e]
    have hpr : 0 < (P - x) * (1 - x) := mul_pos (by linarith) (by linarith)
    have hpr1 : (P - x) * (1 - x) < 1 := by nlinarith
    have : γ / (n : ℝ) * ((P - x) * (1 - x)) < 1 := by nlinarith
    exact mul_pos (mul_pos (by linarith) h0) (by linarith)
  have hf0 : f P 0 (γ / (n : ℝ)) = 0 := by unfold f; ring
  have hfP : f P P (γ / (n : ℝ)) = 0 := by unfold f; ring
  have hmid : 0 < f P Ψs (γ / (n : ℝ)) :=
    lt_of_lt_of_le (hpos (P / 2) ⟨by linarith, by linarith⟩)
      (hmax ⟨by linarith, by linarith⟩)
  have hint : ∀ Ψ ∈ Set.Icc 0 P, f P Ψ (γ / (n : ℝ)) = f P Ψs (γ / (n : ℝ)) →
      Ψ ∈ Set.Ioo 0 P := by
    rintro x ⟨h0, h1⟩ hx
    refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_⟩
    · rintro rfl; rw [hf0] at hx; linarith
    · rintro rfl; rw [hfP] at hx; linarith
  have hΨsI := hint Ψs hΨs rfl
  have hcrit : ∀ Ψ ∈ Set.Ioo 0 P, f P Ψ (γ / (n : ℝ)) = f P Ψs (γ / (n : ℝ)) →
      Lam γ Ψ P n = 0 := by
    intro x hx he
    have hloc : IsLocalMax (fun ψ => f P ψ (γ / (n : ℝ))) x := by
      refine IsMaxOn.isLocalMax (s := Set.Icc 0 P) ?_ (Icc_mem_nhds hx.1 hx.2)
      intro y hy
      show f P y (γ / (n : ℝ)) ≤ f P x (γ / (n : ℝ))
      rw [he]; exact hmax hy
    exact hloc.hasDerivAt_eq_zero (hL x)
  have hL0 := hcrit Ψs hΨsI rfl
  refine ⟨hL, Ψs, hΨsI, hmid, ?_, ?_⟩
  · intro x hx hne
    rcases (show f P x (γ / (n : ℝ)) ≤ f P Ψs (γ / (n : ℝ)) from hmax hx).lt_or_eq with h | h
    · exact h
    · exact absurd (hanti.injOn (Set.Ioo_subset_Icc_self (hint x hx h)) hΨs
        (by rw [hcrit x (hint x hx h) h, hL0])) hne
  · intro x hx
    constructor
    · intro h0
      exact hanti.injOn (Set.Ioo_subset_Icc_self hx) hΨs (by rw [h0, hL0])
    · rintro rfl; exact hL0
end

section
open BlockchainMarketPower

theorem bmp_f_lt_price (Ψ g P P' : ℝ) (hg0 : 0 ≤ g) (hg1 : g < 1) (hΨ0 : 0 < Ψ) (hΨP : Ψ ≤ P)
    (hPP' : P < P') (hP'1 : P' ≤ 1) : f P Ψ g < f P' Ψ g := by
  have key : f P' Ψ g - f P Ψ g = Ψ * (P' - P) * (1 / 2 - g / 8 * ((P' + P - 2 * Ψ) * (1 - Ψ))) := by
    unfold f; ring
  have h1 : (P' + P - 2 * Ψ) * (1 - Ψ) ≤ 2 := by nlinarith
  have h2 : g / 8 * ((P' + P - 2 * Ψ) * (1 - Ψ)) ≤ g / 4 := by nlinarith
  have : 0 < Ψ * (P' - P) * (1 / 2 - g / 8 * ((P' + P - 2 * Ψ) * (1 - Ψ))) := by
    apply mul_pos (mul_pos hΨ0 (by linarith)); linarith
  linarith

theorem bmp_f_le_price (Ψ g P P' : ℝ) (hg0 : 0 ≤ g) (hg1 : g < 1) (hΨ0 : 0 < Ψ) (hΨP : Ψ ≤ P)
    (hPP' : P ≤ P') (hP'1 : P' ≤ 1) : f P Ψ g ≤ f P' Ψ g := by
  rcases hPP'.lt_or_eq with h | h
  · exact (bmp_f_lt_price Ψ g P P' hg0 hg1 hΨ0 hΨP h hP'1).le
  · rw [h]

theorem bmp_f_lt_param (P Ψ g g' : ℝ) (hΨ0 : 0 < Ψ) (hΨP : Ψ < P) (hΨ1 : Ψ < 1) (hg : g < g') :
    f P Ψ g' < f P Ψ g := by
  have key : f P Ψ g - f P Ψ g' = (g' - g) / 8 * ((P - Ψ) ^ 2 * Ψ * (1 - Ψ)) := by unfold f; ring
  have : 0 < (g' - g) / 8 * ((P - Ψ) ^ 2 * Ψ * (1 - Ψ)) := by
    apply mul_pos (by linarith)
    apply mul_pos (mul_pos (by nlinarith) hΨ0) (by linarith)
  linarith

theorem bmp_f_le_param (P Ψ g g' : ℝ) (hΨ0 : 0 < Ψ) (hΨP : Ψ < P) (hΨ1 : Ψ < 1) (hg : g ≤ g') :
    f P Ψ g' ≤ f P Ψ g := by
  rcases hg.lt_or_eq with h | h
  · exact (bmp_f_lt_param P Ψ g g' hΨ0 hΨP hΨ1 h).le
  · rw [h]

/-- `f(P, Ψ; g) ≤ f(P', Ψs; g)` on `0 < Ψ < P ≤ P' ≤ 1`, strictly unless `P = P'` and `Ψ = Ψs`. -/
theorem bmp_f_le_star (g P P' Ψ Ψs : ℝ) (hg0 : 0 < g) (hg1 : g < 1) (hP'1 : P' ≤ 1)
    (hmax : ∀ Ψ ∈ Set.Icc 0 P', Ψ ≠ Ψs → f P' Ψ g < f P' Ψs g)
    (hΨ0 : 0 < Ψ) (hΨP : Ψ < P) (hPP' : P ≤ P') :
    f P Ψ g ≤ f P' Ψs g ∧ (P < P' ∨ Ψ ≠ Ψs → f P Ψ g < f P' Ψs g) := by
  have hmem : Ψ ∈ Set.Icc 0 P' := ⟨hΨ0.le, by linarith⟩
  have h2 : f P' Ψ g ≤ f P' Ψs g := by
    by_cases h : Ψ = Ψs
    · rw [h]
    · exact (hmax Ψ hmem h).le
  have h1 := bmp_f_le_price Ψ g P P' hg0.le hg1 hΨ0 hΨP.le hPP' hP'1
  refine ⟨h1.trans h2, ?_⟩
  rintro (h | h)
  · exact (bmp_f_lt_price Ψ g P P' hg0.le hg1 hΨ0 hΨP.le h hP'1).trans_le h2
  · exact h1.trans_lt (hmax Ψ hmem h)

end

open BlockchainMarketPower in
theorem bmp_manufacturer {N : ℕ} (p : Params N) (σ : Strategy N)
    (hσ : σ.SuppliersRespond) (x : Order N) :
    (p.IsOptimalOrder σ .NB x ↔
      x.Ξ.card = 1 ∧ x.P = p.priceStar .NB ∧ IsInteriorRoot p.γ 1 x.P x.Ψ) ∧
    (p.IsOptimalOrder σ .B x ↔
      x.Ξ = Finset.univ ∧ x.P = p.priceStar .B ∧ IsInteriorRoot p.γ N x.P x.Ψ) ∧
    (p.IsOptimalOrder σ .NB x → ∀ q : Bool,
      p.util σ .NB q x = f x.P x.Ψ p.γ ∧ 0 < f x.P x.Ψ p.γ) ∧
    (p.IsOptimalOrder σ .B x → ∀ q : Bool,
      p.util σ .B q x = f x.P x.Ψ (p.γ / (N : ℝ)) ∧ 0 < f x.P x.Ψ (p.γ / (N : ℝ))) := by
  have hN := p.N_pos
  have hα1 := p.half_lt_α
  have hα2 := p.α_lt_one
  have hδ0 := p.δ_pos
  have hδ1 := p.δ_le_one
  have hγ0 := p.γ_pos
  have hγ1 := p.γ_lt_one
  let j0 : Fin N := ⟨0, hN⟩
  -- without blockchain
  have hPN : p.priceStar .NB = 2 * p.α - 1 := rfl
  set PN := p.priceStar .NB with hPNdef
  have hPN0 : 0 < PN := by rw [hPN]; linarith
  have hPN1 : PN < 1 := by rw [hPN]; linarith
  obtain ⟨-, Ψn, hΨn, hfn, hmaxn, hrootn⟩ :=
    bmp_psi_star p.γ PN 1 hγ0 hγ1 le_rfl hPN0 hPN1.le
  simp only [Nat.cast_one, div_one] at hfn hmaxn
  have upN : ∀ (q : Bool) (y : Order N), y.Valid → p.util σ .NB q y ≤ f PN Ψn p.γ := by
    intro q y hy
    by_cases hg : y.Ξ.card = 1 ∧ 0 < y.Ψ ∧ y.Ψ < y.P ∧ y.P ≤ 2 * p.α - 1
    · rw [(bmp_util_nb p σ hσ q y hy).1 hg]
      exact (bmp_f_le_star p.γ y.P PN y.Ψ Ψn hγ0 hγ1 hPN1.le hmaxn hg.2.1 hg.2.2.1
        (hPN ▸ hg.2.2.2)).1
    · exact ((bmp_util_nb p σ hσ q y hy).2 hg).trans hfn.le
  have refN : ∀ q : Bool, p.util σ .NB q ⟨PN, Ψn, {j0}⟩ = f PN Ψn p.γ := fun q =>
    (bmp_util_nb p σ hσ q ⟨PN, Ψn, {j0}⟩ ⟨hPN0.le, hΨn.1.le⟩).1
      ⟨Finset.card_singleton _, hΨn.1, hΨn.2, hPN.le⟩
  have fwdN : p.IsOptimalOrder σ .NB x →
      x.Ξ.card = 1 ∧ x.P = PN ∧ x.Ψ = Ψn ∧ ∀ q, p.util σ .NB q x = f x.P x.Ψ p.γ := by
    rintro ⟨hx, hopt⟩
    have hge : ∀ q, f PN Ψn p.γ ≤ p.util σ .NB q x := fun q =>
      (refN q).symm ▸ hopt q _ ⟨hPN0.le, hΨn.1.le⟩
    have hg : x.Ξ.card = 1 ∧ 0 < x.Ψ ∧ x.Ψ < x.P ∧ x.P ≤ 2 * p.α - 1 := by
      by_contra hg
      have := (bmp_util_nb p σ hσ true x hx).2 hg
      linarith [hge true]
    have hu : ∀ q, p.util σ .NB q x = f x.P x.Ψ p.γ := fun q => (bmp_util_nb p σ hσ q x hx).1 hg
    have hs := bmp_f_le_star p.γ x.P PN x.Ψ Ψn hγ0 hγ1 hPN1.le hmaxn hg.2.1 hg.2.2.1
      (hPN ▸ hg.2.2.2)
    have hxP : x.P = PN := by
      by_contra h
      have := hs.2 (Or.inl (lt_of_le_of_ne (hPN ▸ hg.2.2.2) h))
      linarith [hge true, hu true]
    have hxΨ : x.Ψ = Ψn := by
      by_contra h
      have := hs.2 (Or.inr h)
      linarith [hge true, hu true]
    exact ⟨hg.1, hxP, hxΨ, hu⟩
  -- with blockchain
  have hPB : p.priceStar .B = 2 * (p.α + p.δ * (1 - p.α)) - 1 := rfl
  set PB := p.priceStar .B with hPBdef
  have hPB0 : 0 < PB := by rw [hPB]; nlinarith
  have hPB1 : PB ≤ 1 := by rw [hPB]; nlinarith
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hgN0 : 0 < p.γ / (N : ℝ) := div_pos hγ0 (by linarith)
  have hgN1 : p.γ / (N : ℝ) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  obtain ⟨-, Ψb, hΨb, hfb, hmaxb, hrootb⟩ := bmp_psi_star p.γ PB N hγ0 hγ1 hN hPB0 hPB1
  have hcardU : (Finset.univ : Finset (Fin N)).card = N := by simp
  have hcardle : ∀ y : Order N, y.Ξ.Nonempty → p.γ / (N : ℝ) ≤ p.γ / (y.Ξ.card : ℝ) := by
    intro y hne
    have h1 : (1 : ℝ) ≤ (y.Ξ.card : ℝ) := by exact_mod_cast hne.card_pos
    have h2 : (y.Ξ.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_le_univ y.Ξ).trans (by simp)
    exact div_le_div_of_nonneg_left hγ0.le (by linarith) h2
  have upB : ∀ (q : Bool) (y : Order N), y.Valid → p.util σ .B q y ≤ f PB Ψb (p.γ / N) := by
    intro q y hy
    by_cases hg : y.Ξ.Nonempty ∧ 0 < y.Ψ ∧ y.Ψ < y.P ∧ y.P ≤ 2 * (p.α + p.δ * (1 - p.α)) - 1
    · rw [(bmp_util_b p σ hσ q y hy).1 hg]
      refine (bmp_f_le_param y.P y.Ψ _ _ hg.2.1 hg.2.2.1
        (by linarith [hg.2.2.1, (hPB ▸ hg.2.2.2 : y.P ≤ PB)]) (hcardle y hg.1)).trans ?_
      exact (bmp_f_le_star (p.γ / N) y.P PB y.Ψ Ψb hgN0 hgN1 hPB1 hmaxb hg.2.1 hg.2.2.1
        (hPB ▸ hg.2.2.2)).1
    · exact ((bmp_util_b p σ hσ q y hy).2 hg).trans hfb.le
  have refB : ∀ q : Bool, p.util σ .B q ⟨PB, Ψb, Finset.univ⟩ = f PB Ψb (p.γ / N) := by
    intro q
    rw [(bmp_util_b p σ hσ q ⟨PB, Ψb, Finset.univ⟩ ⟨hPB0.le, hΨb.1.le⟩).1
      ⟨⟨j0, Finset.mem_univ _⟩, hΨb.1, hΨb.2, hPB.le⟩]
    simp only [hcardU]
  have fwdB : p.IsOptimalOrder σ .B x →
      x.Ξ = Finset.univ ∧ x.P = PB ∧ x.Ψ = Ψb ∧
        ∀ q, p.util σ .B q x = f x.P x.Ψ (p.γ / N) := by
    rintro ⟨hx, hopt⟩
    have hge : ∀ q, f PB Ψb (p.γ / N) ≤ p.util σ .B q x := fun q =>
      (refB q).symm ▸ hopt q _ ⟨hPB0.le, hΨb.1.le⟩
    have hg : x.Ξ.Nonempty ∧ 0 < x.Ψ ∧ x.Ψ < x.P ∧ x.P ≤ 2 * (p.α + p.δ * (1 - p.α)) - 1 := by
      by_contra hg
      have := (bmp_util_b p σ hσ true x hx).2 hg
      linarith [hge true]
    have hu : ∀ q, p.util σ .B q x = f x.P x.Ψ (p.γ / (x.Ξ.card : ℝ)) := fun q =>
      (bmp_util_b p σ hσ q x hx).1 hg
    have hs := bmp_f_le_star (p.γ / N) x.P PB x.Ψ Ψb hgN0 hgN1 hPB1 hmaxb hg.2.1 hg.2.2.1
      (hPB ▸ hg.2.2.2)
    have hΨ1 : x.Ψ < 1 := by linarith [hg.2.2.1, (hPB ▸ hg.2.2.2 : x.P ≤ PB)]
    have hxU : x.Ξ = Finset.univ := by
      by_contra h
      have hlt : x.Ξ.card < N := by
        have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h)
        rwa [hcardU] at this
      have hlt' : p.γ / (N : ℝ) < p.γ / (x.Ξ.card : ℝ) := by
        have h1 : (1 : ℝ) ≤ (x.Ξ.card : ℝ) := by exact_mod_cast hg.1.card_pos
        exact div_lt_div_of_pos_left hγ0 (by linarith) (by exact_mod_cast hlt)
      have := bmp_f_lt_param x.P x.Ψ _ _ hg.2.1 hg.2.2.1 hΨ1 hlt'
      linarith [hge true, hu true, hs.1]
    have hu' : ∀ q, p.util σ .B q x = f x.P x.Ψ (p.γ / N) := by
      intro q; rw [hu q, hxU, hcardU]
    have hxP : x.P = PB := by
      by_contra h
      have := hs.2 (Or.inl (lt_of_le_of_ne (hPB ▸ hg.2.2.2) h))
      linarith [hge true, hu' true]
    have hxΨ : x.Ψ = Ψb := by
      by_contra h
      have := hs.2 (Or.inr h)
      linarith [hge true, hu' true]
    exact ⟨hxU, hxP, hxΨ, hu'⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h q => ?_, fun h q => ?_⟩
  · obtain ⟨h1, hP, hΨ, -⟩ := fwdN h
    refine ⟨h1, hP, ?_⟩
    rw [hP, hΨ]
    exact ⟨hΨn.1, hΨn.2, (hrootn Ψn hΨn).2 rfl⟩
  · obtain ⟨h1, hP, h0, hlt, hL⟩ := h
    have hΨ : x.Ψ = Ψn := (hrootn x.Ψ ⟨h0, hP ▸ hlt⟩).1 (hP ▸ hL)
    have hx : x.Valid := ⟨by linarith, h0.le⟩
    refine ⟨hx, fun q y hy => ?_⟩
    rw [(bmp_util_nb p σ hσ q x hx).1 ⟨h1, h0, hlt, hP ▸ hPN.le⟩, hP, hΨ]
    exact upN q y hy
  · obtain ⟨h1, hP, hΨ, -⟩ := fwdB h
    refine ⟨h1, hP, ?_⟩
    rw [hP, hΨ]
    exact ⟨hΨb.1, hΨb.2, (hrootb Ψb hΨb).2 rfl⟩
  · obtain ⟨h1, hP, h0, hlt, hL⟩ := h
    have hΨ : x.Ψ = Ψb := (hrootb x.Ψ ⟨h0, hP ▸ hlt⟩).1 (hP ▸ hL)
    have hx : x.Valid := ⟨by linarith, h0.le⟩
    refine ⟨hx, fun q y hy => ?_⟩
    rw [(bmp_util_b p σ hσ q x hx).1 ⟨h1 ▸ ⟨j0, Finset.mem_univ _⟩, h0, hlt, hP ▸ hPB.le⟩,
      h1, hcardU, hP, hΨ]
    exact upB q y hy
  · obtain ⟨-, hP, hΨ, hu⟩ := fwdN h
    exact ⟨hu q, by rw [hP, hΨ]; exact hfn⟩
  · obtain ⟨-, hP, hΨ, hu⟩ := fwdB h
    exact ⟨hu q, by rw [hP, hΨ]; exact hfb⟩
open BlockchainMarketPower

theorem enb_profit (n : ℕ) (Ψ e' e : ℝ) :
    supplierProfit .NB n Ψ e' e = Real.sqrt e' * Real.sqrt e ^ (n - 1) * Ψ - e' / 2 := by
  simp only [supplierProfit, noRecallProb, rho]; ring

theorem enb_br (K t : ℝ) (hK : 0 ≤ K) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, K * s - s ^ 2 / 2 ≤ K * t - t ^ 2 / 2) ↔ t = min K 1 := by
  constructor
  · intro h
    rcases le_total K 1 with hK1 | hK1
    · rw [min_eq_left hK1]
      have := h K ⟨hK, hK1⟩
      nlinarith [sq_nonneg (K - t)]
    · rw [min_eq_right hK1]
      have := h 1 ⟨zero_le_one, le_rfl⟩
      by_contra hne
      have : t < 1 := lt_of_le_of_ne ht1 hne
      nlinarith
  · rintro rfl s ⟨hs0, hs1⟩
    rcases le_total K 1 with hK1 | hK1
    · rw [min_eq_left hK1]; nlinarith [sq_nonneg (K - s)]
    · rw [min_eq_right hK1]; nlinarith

theorem enb_sym_iff (n : ℕ) (Ψ e : ℝ) (hΨ : 0 ≤ Ψ) :
    IsSymEffort .NB n Ψ e ↔
      e ∈ Set.Icc (0 : ℝ) 1 ∧ Real.sqrt e = min (Ψ * Real.sqrt e ^ (n - 1)) 1 := by
  unfold IsSymEffort
  simp only [enb_profit]
  constructor
  · rintro ⟨⟨he0, he1⟩, h⟩
    refine ⟨⟨he0, he1⟩, ?_⟩
    have hK : 0 ≤ Ψ * Real.sqrt e ^ (n - 1) := by positivity
    refine (enb_br _ _ hK (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr he1)).1 ?_
    intro s ⟨hs0, hs1⟩
    have := h (s ^ 2) ⟨by positivity, by nlinarith⟩
    rw [Real.sqrt_sq hs0] at this
    have hee : Real.sqrt e ^ 2 = e := Real.sq_sqrt he0
    rw [hee]; linarith
  · rintro ⟨⟨he0, he1⟩, h⟩
    refine ⟨⟨he0, he1⟩, ?_⟩
    have hK : 0 ≤ Ψ * Real.sqrt e ^ (n - 1) := by positivity
    have hb := (enb_br _ _ hK (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr he1)).2 h
    intro e' ⟨he'0, he'1⟩
    have := hb (Real.sqrt e') ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr he'1⟩
    rw [Real.sq_sqrt he'0, Real.sq_sqrt he0] at this
    nlinarith

theorem anb_accepts_iff (n : ℕ) (Ψ e : ℝ) (hΨ : 0 ≤ Ψ) (h : IsSymEffort .NB n Ψ e) :
    Accepts .NB n Ψ e ↔ 0 < e := by
  obtain ⟨⟨he0, he1⟩, ht⟩ := (enb_sym_iff n Ψ e hΨ).1 h
  unfold Accepts
  rw [enb_profit]
  set t := Real.sqrt e with htd
  have het : e = t ^ 2 := (Real.sq_sqrt he0).symm
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hle : t ≤ Ψ * t ^ (n - 1) := by
    calc t = min (Ψ * t ^ (n - 1)) 1 := ht
      _ ≤ _ := min_le_left _ _
  constructor
  · intro hp
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · rw [het, ← h0] at hp ⊢
      rcases Nat.eq_zero_or_pos (n - 1) with hn | hn
      · rw [hn] at hp; norm_num at hp
      · rw [zero_pow hn.ne'] at hp; norm_num at hp
    · rw [het]; positivity
  · intro he
    have h0 : 0 < t := Real.sqrt_pos.mpr he
    rw [het]
    nlinarith

theorem bmp_accepts_nb (n : ℕ) (hn : 1 ≤ n) (Ψ : ℝ) (hΨ : 0 ≤ Ψ) :
    BlockchainMarketPower.IsSymEffort .NB n Ψ (BlockchainMarketPower.printedEffort .NB n Ψ) ∧
      (BlockchainMarketPower.Accepts .NB n Ψ (BlockchainMarketPower.printedEffort .NB n Ψ) ↔
        n = 1 ∧ 0 < Ψ) ∧
      ∀ e : ℝ, BlockchainMarketPower.IsSymEffort .NB n Ψ e →
        (BlockchainMarketPower.Accepts .NB n Ψ e ↔ 0 < e) := by
  have hsym : IsSymEffort .NB n Ψ (printedEffort .NB n Ψ) := by
    rw [enb_sym_iff n Ψ _ hΨ]
    unfold printedEffort
    split_ifs with h1
    · subst h1
      rw [Nat.sub_self, pow_zero, mul_one]
      rcases le_total Ψ 1 with hΨ1 | hΨ1
      · have : Ψ ^ 2 ≤ 1 := by nlinarith
        rw [min_eq_left this, Real.sqrt_sq hΨ, min_eq_left hΨ1]
        exact ⟨⟨by positivity, this⟩, rfl⟩
      · have : 1 ≤ Ψ ^ 2 := by nlinarith
        rw [min_eq_right this, Real.sqrt_one, min_eq_right hΨ1]
        exact ⟨⟨zero_le_one, le_rfl⟩, rfl⟩
    · refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.sqrt_zero, zero_pow (by omega), mul_zero, min_eq_left zero_le_one]
  refine ⟨hsym, ?_, fun e he => anb_accepts_iff n Ψ e hΨ he⟩
  rw [anb_accepts_iff n Ψ _ hΨ hsym]
  unfold printedEffort
  split_ifs with h1
  · simp only [h1, true_and]
    constructor
    · intro h
      rcases eq_or_lt_of_le hΨ with h0 | h0
      · rw [← h0] at h; norm_num at h
      · exact h0
    · intro h; exact lt_min (by positivity) zero_lt_one
  · simp [h1]

theorem bmp_b_sym (n : ℕ) (Ψ : ℝ) (hΨ : 0 ≤ Ψ) : IsSymEffort .B n Ψ (min (Ψ ^ 2) 1) := by
  have hm : min (Ψ ^ 2) 1 = min Ψ 1 ^ 2 := by
    rcases le_total Ψ 1 with h | h
    · rw [min_eq_left h, min_eq_left (by nlinarith)]
    · rw [min_eq_right h, min_eq_right (by nlinarith), one_pow]
  have ht0 : 0 ≤ min Ψ 1 := le_min hΨ zero_le_one
  have ht1 : min Ψ 1 ≤ 1 := min_le_right _ _
  have hb := (enb_br Ψ (min Ψ 1) hΨ ht0 ht1).2 rfl
  refine ⟨⟨by positivity, min_le_right _ _⟩, ?_⟩
  intro e' ⟨he'0, he'1⟩
  rw [BMPUtilB.profit_b, BMPUtilB.profit_b, hm, Real.sqrt_sq ht0]
  have := hb (Real.sqrt e') ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr he'1⟩
  rw [Real.sq_sqrt he'0] at this
  linarith

open BlockchainMarketPower in
theorem bmp_prop31 {N : ℕ} (p : Params N) (χ : ℝ) (hχ : 0 < χ) :
    (∃ σ : Strategy N, p.IsSPNE χ σ ∧
      ∀ (r : Regime) (P Ψ : ℝ) (Ξ : Finset (Fin N)), 0 ≤ P → 0 ≤ Ψ → Ξ.Nonempty →
        σ.effort r P Ψ Ξ = printedEffort r Ξ.card Ψ) ∧
    ∀ σ : Strategy N, p.IsSPNE χ σ → ∀ ΨNB ΨB : ℝ,
      IsInteriorRoot p.γ 1 (p.priceStar .NB) ΨNB →
      IsInteriorRoot p.γ N (p.priceStar .B) ΨB →
      (∀ q : Bool, p.Omega σ q =
        f (p.priceStar .B) ΨB (p.γ / (N : ℝ)) - f (p.priceStar .NB) ΨNB p.γ) ∧
      (σ.adopt ↔
        χ ≤ f (p.priceStar .B) ΨB (p.γ / (N : ℝ)) - f (p.priceStar .NB) ΨNB p.γ) := by
  have hN := p.N_pos
  have hα1 := p.half_lt_α
  have hα2 := p.α_lt_one
  have hδ0 := p.δ_pos
  have hδ1 := p.δ_le_one
  have hγ0 := p.γ_pos
  have hγ1 := p.γ_lt_one
  have hPN : p.priceStar .NB = 2 * p.α - 1 := rfl
  have hPB : p.priceStar .B = 2 * (p.α + p.δ * (1 - p.α)) - 1 := rfl
  have hPN0 : 0 < p.priceStar .NB := by rw [hPN]; linarith
  have hPN1 : p.priceStar .NB ≤ 1 := by rw [hPN]; linarith
  have hPB0 : 0 < p.priceStar .B := by rw [hPB]; nlinarith
  have hPB1 : p.priceStar .B ≤ 1 := by rw [hPB]; nlinarith
  obtain ⟨-, Ψn, hΨn, -, -, hrootn⟩ := bmp_psi_star p.γ _ 1 hγ0 hγ1 le_rfl hPN0 hPN1
  obtain ⟨-, Ψb, hΨb, -, -, hrootb⟩ := bmp_psi_star p.γ _ N hγ0 hγ1 hN hPB0 hPB1
  let eff : Regime → ℝ → ℝ → Finset (Fin N) → ℝ := fun r _ Ψ Ξ => printedEffort r Ξ.card Ψ
  have hresp : ∀ σ : Strategy N, σ.effort = eff → σ.SuppliersRespond := by
    intro σ hσ r P Ψ Ξ _ hΨ hΞ
    rw [hσ]
    have hn : 1 ≤ Ξ.card := Finset.card_pos.mpr hΞ
    cases r
    · exact (bmp_accepts_nb _ hn Ψ hΨ).1
    · exact bmp_b_sym Ξ.card Ψ hΨ
  let j0 : Fin N := ⟨0, hN⟩
  let ord : Regime → Order N := fun r => match r with
    | .NB => ⟨p.priceStar .NB, Ψn, {j0}⟩
    | .B => ⟨p.priceStar .B, Ψb, Finset.univ⟩
  let σ0 : Strategy N := ⟨eff, ord, False⟩
  have h0 : σ0.SuppliersRespond := hresp σ0 rfl
  have optN : p.IsOptimalOrder σ0 .NB (ord .NB) :=
    (bmp_manufacturer p σ0 h0 (ord .NB)).1.2
      ⟨Finset.card_singleton _, rfl, hΨn.1, hΨn.2, (hrootn Ψn hΨn).2 rfl⟩
  have optB : p.IsOptimalOrder σ0 .B (ord .B) :=
    (bmp_manufacturer p σ0 h0 (ord .B)).2.1.2
      ⟨rfl, rfl, hΨb.1, hΨb.2, (hrootb Ψb hΨb).2 rfl⟩
  have hOm : ∀ q, p.Omega σ0 q =
      f (p.priceStar .B) Ψb (p.γ / (N : ℝ)) - f (p.priceStar .NB) Ψn p.γ := by
    intro q
    unfold Params.Omega
    rw [((bmp_manufacturer p σ0 h0 (ord .B)).2.2.2 optB q).1,
      ((bmp_manufacturer p σ0 h0 (ord .NB)).2.2.1 optN q).1]
  let σ : Strategy N := ⟨eff, ord, χ ≤ p.Omega σ0 true⟩
  refine ⟨⟨σ, ⟨hresp σ rfl, fun r => ?_, fun q => ?_⟩, fun r P Ψ Ξ _ _ _ => rfl⟩, ?_⟩
  · cases r
    · exact optN
    · exact optB
  · show χ ≤ p.Omega σ0 true ↔ χ ≤ p.Omega σ0 q
    rw [hOm, hOm]
  · rintro τ ⟨hτr, hτo, hτa⟩ ΨNB ΨB hNB hB
    have eNB : ΨNB = Ψn := (hrootn ΨNB ⟨hNB.1, hNB.2.1⟩).1 hNB.2.2
    have eB : ΨB = Ψb := (hrootb ΨB ⟨hB.1, hB.2.1⟩).1 hB.2.2
    obtain ⟨-, hPx, hrx⟩ := (bmp_manufacturer p τ hτr (τ.order .NB)).1.1 (hτo .NB)
    obtain ⟨-, hPy, hry⟩ := (bmp_manufacturer p τ hτr (τ.order .B)).2.1.1 (hτo .B)
    rw [hPx] at hrx
    rw [hPy] at hry
    have ex : (τ.order .NB).Ψ = Ψn := (hrootn _ ⟨hrx.1, hrx.2.1⟩).1 hrx.2.2
    have ey : (τ.order .B).Ψ = Ψb := (hrootb _ ⟨hry.1, hry.2.1⟩).1 hry.2.2
    have hOmτ : ∀ q, p.Omega τ q =
        f (p.priceStar .B) ΨB (p.γ / (N : ℝ)) - f (p.priceStar .NB) ΨNB p.γ := by
      intro q
      unfold Params.Omega
      rw [((bmp_manufacturer p τ hτr (τ.order .B)).2.2.2 (hτo .B) q).1,
        ((bmp_manufacturer p τ hτr (τ.order .NB)).2.2.1 (hτo .NB) q).1, hPx, hPy, ex, ey, eNB, eB]
    exact ⟨hOmτ, (hτa true).trans (by rw [hOmτ])⟩

open BlockchainMarketPower in
theorem solution {N : ℕ} (p : Params N) :
    ∃ Ωstar : ℝ, 0 < Ωstar ∧ ∀ χ : ℝ, 0 < χ →
      (∃ σ : Strategy N, p.IsSPNE χ σ) ∧
      ∀ σ : Strategy N, p.IsSPNE χ σ →
        (∀ q : Bool, p.Omega σ q = Ωstar) ∧
        (σ.adopt ↔ χ ≤ Ωstar) ∧
        (χ ≤ Ωstar →
          (σ.order .B).Ξ = Finset.univ ∧ ∀ j : Fin N, j ∈ σ.accepted .B (σ.order .B)) := by
  have hN := p.N_pos
  have hα1 := p.half_lt_α
  have hα2 := p.α_lt_one
  have hδ0 := p.δ_pos
  have hδ1 := p.δ_le_one
  have hγ0 := p.γ_pos
  have hγ1 := p.γ_lt_one
  have hPN : p.priceStar .NB = 2 * p.α - 1 := rfl
  have hPB : p.priceStar .B = 2 * (p.α + p.δ * (1 - p.α)) - 1 := rfl
  have hPN0 : 0 < p.priceStar .NB := by rw [hPN]; linarith
  have hPN1 : p.priceStar .NB ≤ 1 := by rw [hPN]; linarith
  have hPB0 : 0 < p.priceStar .B := by rw [hPB]; nlinarith
  have hPB1 : p.priceStar .B ≤ 1 := by rw [hPB]; nlinarith
  have hPNB : p.priceStar .NB < p.priceStar .B := by
    rw [hPN, hPB]; have : 0 < p.δ * (1 - p.α) := mul_pos hδ0 (by linarith); linarith
  obtain ⟨-, Ψn, hΨn, -, -, hrootn⟩ := bmp_psi_star p.γ _ 1 hγ0 hγ1 le_rfl hPN0 hPN1
  obtain ⟨-, Ψb, hΨb, -, hmaxb, hrootb⟩ := bmp_psi_star p.γ _ N hγ0 hγ1 hN hPB0 hPB1
  have rn : IsInteriorRoot p.γ 1 (p.priceStar .NB) Ψn := ⟨hΨn.1, hΨn.2, (hrootn Ψn hΨn).2 rfl⟩
  have rb : IsInteriorRoot p.γ N (p.priceStar .B) Ψb := ⟨hΨb.1, hΨb.2, (hrootb Ψb hΨb).2 rfl⟩
  refine ⟨f (p.priceStar .B) Ψb (p.γ / (N : ℝ)) - f (p.priceStar .NB) Ψn p.γ, ?_, fun χ hχ => ?_⟩
  · have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 := bmp_f_lt_price Ψn p.γ _ _ hγ0.le hγ1 hΨn.1 hΨn.2.le hPNB hPB1
    have h2 := bmp_f_le_param (p.priceStar .B) Ψn (p.γ / (N : ℝ)) p.γ hΨn.1
      (by linarith [hΨn.2]) (by linarith [hΨn.2]) (div_le_self hγ0.le hNr)
    have h3 : f (p.priceStar .B) Ψn (p.γ / (N : ℝ)) ≤ f (p.priceStar .B) Ψb (p.γ / (N : ℝ)) := by
      by_cases hc : Ψn = Ψb
      · rw [hc]
      · exact (hmaxb Ψn ⟨hΨn.1.le, by linarith [hΨn.2]⟩ hc).le
    linarith
  · have h31 := bmp_prop31 p χ hχ
    obtain ⟨σ0, hσ0, -⟩ := h31.1
    refine ⟨⟨σ0, hσ0⟩, fun σ hσ => ?_⟩
    obtain ⟨hOm, hadopt⟩ := h31.2 σ hσ Ψn Ψb rn rb
    refine ⟨hOm, hadopt, fun _ => ?_⟩
    have hval := (hσ.2.1 .B).1
    obtain ⟨hU, hPx, hrx⟩ := (bmp_manufacturer p σ hσ.1 (σ.order .B)).2.1.1 (hσ.2.1 .B)
    rw [hPx] at hrx
    refine ⟨hU, fun j => ?_⟩
    have hne : (σ.order .B).Ξ.Nonempty := by rw [hU]; exact Finset.univ_nonempty_iff.mpr ⟨j⟩
    have hsym := hσ.1 .B (σ.order .B).P (σ.order .B).Ψ (σ.order .B).Ξ hval.1 hval.2 hne
    set Ψ := (σ.order .B).Ψ with hΨdef
    have hΨ0 : 0 < Ψ := hrx.1
    have hΨ1 : Ψ < 1 := lt_of_lt_of_le hrx.2.1 hPB1
    have hcmp := hsym.2 (Ψ ^ 2) ⟨sq_nonneg _, by nlinarith⟩
    rw [BMPUtilB.profit_b, Real.sqrt_sq hΨ0.le] at hcmp
    have hacc : Accepts .B (σ.order .B).Ξ.card Ψ (σ.effortAt .B (σ.order .B)) := by
      unfold Accepts
      have : 0 < Ψ * Ψ - Ψ ^ 2 / 2 := by nlinarith
      exact lt_of_lt_of_le this hcmp
    unfold Strategy.accepted
    rw [if_pos hacc, hU]
    exact Finset.mem_univ j
