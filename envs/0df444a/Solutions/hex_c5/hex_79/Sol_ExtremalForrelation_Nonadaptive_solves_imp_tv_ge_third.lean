-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.solves_imp_tv_ge_third
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:00:17.223818+00:00
-- url     : https://prove2.me/submissions/7d29398c-46b7-499c-9cc4-e5b33595565d

import Mathlib
import Definitions.hex_28.hex_e7.Def_ExtremalForrelation_Nonadaptive_Instance
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm
import Theorems.hex_94.hex_cd.Thm_ExtremalForrelation_Nonadaptive_corollary_1
import Theorems.hex_b7.hex_57.Thm_ExtremalForrelation_Nonadaptive_orth_basics

open Classical
namespace ExtremalForrelation.Nonadaptive.YaoAux
open ExtremalForrelation.Nonadaptive

lemma uavg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    uavg α f ≤ uavg α g := by
  unfold uavg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

lemma uavg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ uavg α f := by
  unfold uavg; exact div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (by positivity)

lemma uavg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    uavg α (fun a => f a + g a) = uavg α f + uavg α g := by
  unfold uavg; rw [Finset.sum_add_distrib, add_div]

lemma uavg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    uavg α (fun a => f a - g a) = uavg α f - uavg α g := by
  unfold uavg; rw [Finset.sum_sub_distrib, sub_div]

lemma uavg_const_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    uavg α (fun a => c * f a) = c * uavg α f := by
  unfold uavg; rw [← Finset.mul_sum, mul_div_assoc]

lemma uavg_one_le {α : Type*} [Fintype α] : uavg α (fun _ => (1 : ℝ)) ≤ 1 := by
  unfold uavg
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h | h
  · simp [h]
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [div_self (by positivity)]

lemma uavg_one_of_nonempty {α : Type*} [Fintype α] [Nonempty α] :
    uavg α (fun _ => (1 : ℝ)) = 1 := by
  unfold uavg
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [div_self (by have := Fintype.card_pos (α := α); positivity)]

/-- The probabilities of the values of a function under the uniform law sum to 1. -/
lemma sum_uprob_eq_one {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] (F : α → β) :
    ∑ b, uprob (fun a => F a = b) = 1 := by
  unfold uprob uavg
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  rw [div_self (by have := Fintype.card_pos (α := α); positivity)]

lemma uprob_nonneg {α : Type*} [Fintype α] (P : α → Prop) : 0 ≤ uprob P := by
  unfold uprob; exact uavg_nonneg (fun a => by split_ifs <;> norm_num)

/-- Swap a finite sum with a uniform average. -/
lemma sum_uavg {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    ∑ b, uavg α (fun a => f a b) = uavg α (fun a => ∑ b, f a b) := by
  unfold uavg; rw [← Finset.sum_div, Finset.sum_comm]

lemma tv_nonneg {α : Type*} [Fintype α] (μ ν : α → ℝ) : 0 ≤ tv μ ν := by
  unfold tv; exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun a _ => abs_nonneg _))

lemma tv_triangle {α : Type*} [Fintype α] (μ ν ρ : α → ℝ) : tv μ ν ≤ tv μ ρ + tv ν ρ := by
  unfold tv
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum; intro a _
  calc |μ a - ν a| = |(μ a - ρ a) - (ν a - ρ a)| := by ring_nf
    _ ≤ |μ a - ρ a| + |ν a - ρ a| := abs_sub _ _

lemma tv_le_one {α : Type*} [Fintype α] (μ ν : α → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ a, 0 ≤ ν a)
    (hμ1 : ∑ a, μ a ≤ 1) (hν1 : ∑ a, ν a ≤ 1) : tv μ ν ≤ 1 := by
  unfold tv
  have : ∑ a, |μ a - ν a| ≤ ∑ a, (μ a + ν a) := by
    apply Finset.sum_le_sum; intro a _
    rw [abs_le]; constructor <;> linarith [hμ a, hν a]
  rw [Finset.sum_add_distrib] at this
  linarith

lemma sum_uprob_mul {α β : Type*} [Fintype α] [Fintype β] (F : α → β) (g : β → ℝ) :
    ∑ b, uprob (fun a => F a = b) * g b = uavg α (fun a => g (F a)) := by
  unfold uprob uavg
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl; intro a _
  simp

lemma le_uavg {α : Type*} [Fintype α] [Nonempty α] {f : α → ℝ} {c : ℝ} (h : ∀ a, c ≤ f a) :
    c ≤ uavg α f := by
  have := uavg_mono (f := fun _ => c) h
  rw [show (fun _ : α => c) = (fun _ => c * 1) by simp, uavg_const_mul, uavg_one_of_nonempty,
    mul_one] at this
  exact this

lemma grass_nonempty {n : ℕ} : Nonempty (Grass n) := by
  let b : Fin (n / 2) → V n := fun i => Pi.single (Fin.castLE (Nat.div_le_self n 2) i) 1
  have hb : LinearIndependent (ZMod 2) b := by
    have := (Pi.basisFun (ZMod 2) (Fin n)).linearIndependent
    have hinj : Function.Injective (Fin.castLE (Nat.div_le_self n 2)) := Fin.castLE_injective _
    have h2 := this.comp _ hinj
    convert h2 using 1
    funext i; simp [b]
  exact ⟨⟨Submodule.span (ZMod 2) (Set.range b), by
    rw [finrank_span_eq_card hb]; simp⟩⟩

lemma equiv_nonempty {n : ℕ} (K : Grass n) (hn : 4 ∣ n) :
    Nonempty ((V n ⧸ K.1) ≃ (V n ⧸ orth K.1)) := by
  have h1 := (orth_basics K.1).2.2.2
  have h2 := (orth_basics (orth K.1)).2.2.2
  rw [(orth_basics K.1).1] at h2
  rw [K.2] at h1 h2
  have : Nat.card (V n ⧸ K.1) = Nat.card (V n ⧸ orth K.1) := by
    rw [h1, h2]; congr 1; omega
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
  exact Fintype.card_eq.1 this

lemma sum_mu_eq_one {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (s : ZMod 2) :
    ∑ τ, mu Q s τ = 1 := by
  have := grass_nonempty (n := n)
  unfold mu
  rw [sum_uavg]
  have : ∀ K : Grass n, ∑ τ, muK Q s K.1 τ = 1 := by
    intro K
    have := equiv_nonempty K hn
    unfold muK
    rw [sum_uavg]
    have : ∀ π : (V n ⧸ K.1) ≃ (V n ⧸ orth K.1), ∑ τ, muKP Q s K.1 π τ = 1 := fun π => by
      unfold muKP; exact sum_uprob_eq_one _
    simp_rw [this]
    exact uavg_one_of_nonempty
  simp_rw [this]
  exact uavg_one_of_nonempty

/-- `∑_τ μ_s(τ) g(τ)` is the expectation of `g` of the transcript over the hard instance. -/
lemma sum_mu_mul {n : ℕ} (Q : Finset (V n)) (s : ZMod 2) (g : Transcript Q → ℝ) :
    ∑ τ, mu Q s τ * g τ = uavg (Grass n) (fun K => uavg ((V n ⧸ K.1) ≃ (V n ⧸ orth K.1))
      (fun π => uavg (V n ⧸ K.1 → ZMod 2) (fun h =>
        g (transcript Q (fFun K.1 π h) (gFun K.1 π (hbarOf K.1 π h s)))))) := by
  unfold mu
  simp_rw [mul_comm _ (g _), ← uavg_const_mul]
  rw [sum_uavg]
  congr 1; funext K
  unfold muK
  simp_rw [← uavg_const_mul]
  rw [sum_uavg]
  congr 1; funext π
  unfold muKP
  simp_rw [mul_comm (g _)]
  exact sum_uprob_mul _ g

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

lemma ite_one_eq (z : ZMod 2) : (if z = 1 then (1:ℝ) else 0) = 1 - (if z = 0 then 1 else 0) := by
  rcases zmod2_cases z with h | h <;> subst h <;> simp

end ExtremalForrelation.Nonadaptive.YaoAux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.YaoAux in
theorem solution {n q : ℕ} (hn : 4 ∣ n) (A : RandNonadaptiveAlg n q)
    (hA : Solves A) :
    ∃ ω : A.Ω, (1 : ℝ) / 3 ≤ tv (mu (A.queries ω) 0) (mu (A.queries ω) 1) := by
  have := grass_nonempty (n := n)
  -- P s ω : probability that seed ω outputs `s` under μ_s
  set P : ZMod 2 → A.Ω → ℝ := fun s ω =>
    ∑ τ, mu (A.queries ω) s τ * (if A.decide ω τ = s then 1 else 0) with hP
  -- averaged success ≥ 2/3
  have havg : ∀ s : ZMod 2, (2 : ℝ) / 3 ≤ ∑ ω, A.w ω * P s ω := by
    intro s
    have hsum : ∑ ω, A.w ω * P s ω = uavg (Grass n) (fun K => uavg ((V n ⧸ K.1) ≃ (V n ⧸ orth K.1))
        (fun π => uavg (V n ⧸ K.1 → ZMod 2) (fun h =>
          successProb A (fFun K.1 π h) (gFun K.1 π (hbarOf K.1 π h s)) s))) := by
      simp only [hP, sum_mu_mul]
      unfold successProb
      simp_rw [← uavg_const_mul]
      rw [sum_uavg]; congr 1; funext K
      rw [sum_uavg]; congr 1; funext π
      rw [sum_uavg]; rfl
    rw [hsum]
    apply le_uavg; intro K
    have := equiv_nonempty K hn
    apply le_uavg; intro π
    apply le_uavg; intro h
    apply hA
    unfold IsPromised
    exact (corollary_1 hn K.1 K.2 π h s).2.2
  -- P 0 ω + P 1 ω ≤ 1 + tv
  have hpair : ∀ ω, P 0 ω + P 1 ω ≤ 1 + tv (mu (A.queries ω) 0) (mu (A.queries ω) 1) := by
    intro ω
    set μ0 := mu (A.queries ω) 0
    set μ1 := mu (A.queries ω) 1
    set D : Transcript (A.queries ω) → ℝ := fun τ => if A.decide ω τ = 0 then 1 else 0
    have hD1 : ∀ τ, (if A.decide ω τ = 1 then (1 : ℝ) else 0) = 1 - D τ := by
      intro τ
      simp only [D]
      exact ite_one_eq _
    have e1 : P 1 ω = 1 - ∑ τ, μ1 τ * D τ := by
      simp only [hP]
      simp_rw [hD1, mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [sum_mu_eq_one hn]
    have e0 : P 0 ω = ∑ τ, μ0 τ * D τ := rfl
    rw [e0, e1]
    have key : ∑ τ, μ0 τ * D τ - ∑ τ, μ1 τ * D τ ≤ tv μ0 μ1 := by
      have h01 : ∑ τ, μ0 τ = ∑ τ, μ1 τ := by rw [sum_mu_eq_one hn, sum_mu_eq_one hn]
      unfold tv
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ τ, μ0 τ * D τ - μ1 τ * D τ ≤ (|μ0 τ - μ1 τ| + (μ0 τ - μ1 τ)) / 2 := by
        intro τ
        have hD : D τ = 0 ∨ D τ = 1 := by simp only [D]; split_ifs <;> simp
        rcases hD with h | h <;> rw [h]
        · simp; linarith [abs_nonneg (μ0 τ - μ1 τ), neg_abs_le (μ0 τ - μ1 τ)]
        · simp; linarith [le_abs_self (μ0 τ - μ1 τ)]
      calc ∑ τ, (μ0 τ * D τ - μ1 τ * D τ) ≤ ∑ τ, (|μ0 τ - μ1 τ| + (μ0 τ - μ1 τ)) / 2 :=
            Finset.sum_le_sum (fun τ _ => hpt τ)
        _ = 1 / 2 * ∑ τ, |μ0 τ - μ1 τ| + (∑ τ, μ0 τ - ∑ τ, μ1 τ) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
        _ = 1 / 2 * ∑ τ, |μ0 τ - μ1 τ| := by rw [h01]; ring
    linarith
  by_contra hcon
  push Not at hcon
  have h0 := havg 0
  have h1 := havg 1
  have hlt : ∑ ω, A.w ω * (P 0 ω + P 1 ω) < ∑ ω, A.w ω * (4 / 3) := by
    have hne : (Finset.univ : Finset A.Ω).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have := A.w_sum; rw [hem, Finset.sum_empty] at this; norm_num at this
    -- strict: some ω has positive weight
    have hpos : ∃ ω, 0 < A.w ω := by
      by_contra hc; push Not at hc
      have : ∑ ω, A.w ω ≤ 0 := Finset.sum_nonpos (fun ω _ => hc ω)
      rw [A.w_sum] at this; norm_num at this
    obtain ⟨ω0, hω0⟩ := hpos
    apply Finset.sum_lt_sum
    · intro ω _
      apply mul_le_mul_of_nonneg_left _ (A.w_nonneg ω)
      linarith [hpair ω, hcon ω]
    · exact ⟨ω0, Finset.mem_univ _, mul_lt_mul_of_pos_left (by linarith [hpair ω0, hcon ω0]) hω0⟩
  rw [← Finset.sum_mul, A.w_sum] at hlt
  simp_rw [mul_add, Finset.sum_add_distrib] at hlt
  linarith
