-- Prove2me | solution 1 for MixedPB.large_tie_mes_outcome_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:22:45.717543+00:00
-- url     : https://prove2.me/submissions/850dd4f4-cd8f-4603-83fe-3fe50a1daf68

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace MixedPB
namespace MESLargeExist

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- If supporters can pay `c(p)` at per-unit rate `x`, some MES rate for `p` lies in `[0, x]`. -/
theorem core_exists_rate_le (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (x : ℝ)
    (hx : 0 ≤ x) (hr : ∀ i, 0 ≤ s.remaining i)
    (hf : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (x * μ p)) :
    ∃ ρ, ρ ≤ x ∧ MESRate I μ s p ρ := by
  have hc : ContinuousOn (fun ρ : ℝ => ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p))
      (Set.Icc 0 x) := by
    apply Continuous.continuousOn
    exact continuous_finsetSum _ (fun i _ => continuous_const.min
      (continuous_id.mul continuous_const))
  have h0 : (fun ρ : ℝ => ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p)) 0 ≤ I.cost p := by
    have : ∀ i ∈ supporters I p, min (s.remaining i) (0 * μ p) = 0 := by
      intro i _; rw [zero_mul]; exact min_eq_right (hr i)
    simp only
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
    exact (I.cost_pos p).le
  obtain ⟨ρ, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc hx hc ⟨h0, hf⟩
  exact ⟨ρ, h2, h1, h3⟩

/-- Existence of the least MES rate, bounded by any rate at which supporters can pay. -/
theorem core_exists_least_rate_le (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P)
    (x : ℝ) (hx : 0 ≤ x) (hr : ∀ i, 0 ≤ s.remaining i)
    (hf : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (x * μ p)) :
    ∃ σ, IsLeastMESRate I μ s p σ ∧ σ ≤ x := by
  obtain ⟨ρ0, hle, hrate⟩ := core_exists_rate_le I μ s p x hx hr hf
  set S : Set ℝ := {ρ | MESRate I μ s p ρ} with hS
  have hne : S.Nonempty := ⟨ρ0, hrate⟩
  have hbdd : BddBelow S := ⟨0, fun ρ h => h.1⟩
  have hclosed : IsClosed S := by
    have : S = {ρ : ℝ | 0 ≤ ρ} ∩
        (fun ρ : ℝ => ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p)) ⁻¹' {I.cost p} := by
      ext ρ; simp [hS, MESRate]
    rw [this]
    refine (isClosed_le continuous_const continuous_id).inter (isClosed_singleton.preimage ?_)
    exact continuous_finsetSum _ (fun i _ => continuous_const.min
      (continuous_id.mul continuous_const))
  refine ⟨sInf S, ⟨hclosed.csInf_mem hne hbdd, fun q hq => csInf_le hbdd hq⟩, ?_⟩
  exact (csInf_le hbdd hrate).trans hle

/-- One MES step conserves `c(chosen) + ∑ remaining` and keeps budgets nonnegative. -/
theorem step_inv (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) (ρ : ℝ)
    (hsel : MESSelects I μ s p ρ) (hr : ∀ i, 0 ≤ s.remaining i) :
    costSet I (mesNext I μ s p ρ).chosen + ∑ i, (mesNext I μ s p ρ).remaining i =
        costSet I s.chosen + ∑ i, s.remaining i ∧
      ∀ i, 0 ≤ (mesNext I μ s p ρ).remaining i := by
  obtain ⟨⟨hp, -⟩, ⟨⟨-, hrate⟩, -⟩, -⟩ := hsel
  refine ⟨?_, fun i => ?_⟩
  · have h1 : costSet I (mesNext I μ s p ρ).chosen = I.cost p + costSet I s.chosen := by
      show ∑ q ∈ insert p s.chosen, I.cost q = _
      rw [Finset.sum_insert hp]
      rfl
    have h2 : ∑ i, (mesNext I μ s p ρ).remaining i =
        ∑ i, s.remaining i - ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p) := by
      show ∑ i, (if i ∈ supporters I p then s.remaining i - min (s.remaining i) (ρ * μ p)
        else s.remaining i) = _
      have : ∀ i, (if i ∈ supporters I p then s.remaining i - min (s.remaining i) (ρ * μ p)
          else s.remaining i) =
          s.remaining i - (if i ∈ supporters I p then min (s.remaining i) (ρ * μ p) else 0) := by
        intro i; split_ifs <;> ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter]
      congr 2
      ext i
      simp
    rw [h1, h2, hrate]
    ring
  · show 0 ≤ (if i ∈ supporters I p then s.remaining i - min (s.remaining i) (ρ * μ p)
      else s.remaining i)
    split_ifs
    · linarith [min_le_left (s.remaining i) (ρ * μ p)]
    · exact hr i

theorem run_inv (I : Instance n P) (μ : P → ℝ) {s u : MESState n P} (h : MESRun I μ s u)
    (hr : ∀ i, 0 ≤ s.remaining i) :
    costSet I u.chosen + ∑ i, u.remaining i = costSet I s.chosen + ∑ i, s.remaining i ∧
      ∀ i, 0 ≤ u.remaining i := by
  induction h with
  | refl s => exact ⟨rfl, hr⟩
  | step s t u p ρ hsel ht _ ih =>
    subst ht
    obtain ⟨h1, h2⟩ := step_inv I μ s p ρ hsel hr
    obtain ⟨h3, h4⟩ := ih h2
    exact ⟨h3.trans h1, h4⟩

theorem exists_least {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P)
    (hr : ∀ i, 0 ≤ s.remaining i) (hμ : 0 < μ p)
    (hf : I.cost p ≤ SupporterFunds I s p) :
    ∃ ρ, IsLeastMESRate I μ s p ρ := by
  set x : ℝ := (∑ i ∈ supporters I p, s.remaining i) / μ p with hx
  have hx0 : 0 ≤ x := div_nonneg (Finset.sum_nonneg fun i _ => hr i) hμ.le
  have hmin : ∀ i ∈ supporters I p, min (s.remaining i) (x * μ p) = s.remaining i := by
    intro i hi
    apply min_eq_left
    rw [hx, div_mul_cancel₀ _ hμ.ne']
    exact Finset.single_le_sum (fun j _ => hr j) hi
  have hf' : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (x * μ p) := by
    rw [Finset.sum_congr rfl hmin]; exact hf
  obtain ⟨σ, hσ, -⟩ := core_exists_least_rate_le I μ s p x hx0 hr hf'
  exact ⟨σ, hσ⟩

theorem least_unique (I : Instance n P) (μ : P → ℝ) (s : MESState n P) (p : P) {ρ σ : ℝ}
    (h1 : IsLeastMESRate I μ s p ρ) (h2 : IsLeastMESRate I μ s p σ) : ρ = σ :=
  le_antisymm (h1.2 σ h2.1) (h2.2 ρ h1.1)

theorem exists_terminal_large_run (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) :
    ∀ k : ℕ, ∀ s : MESState n P, (Finset.univ \ s.chosen).card = k →
      (∀ i, 0 ≤ s.remaining i) → ∃ u, LargeTieMESRun I μ s u ∧ MESTerminal I u := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk hr
  by_cases hterm : MESTerminal I s
  · exact ⟨s, LargeTieMESRun.refl s, hterm⟩
  · unfold MESTerminal at hterm
    push Not at hterm
    set Pur := Finset.univ.filter (fun q => MESPurchasable I s q) with hPur
    have hne : Pur.Nonempty := by
      obtain ⟨q, hq, hf⟩ := hterm
      exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq, hf⟩⟩
    have hex : ∀ q ∈ Pur, ∃ ρ, IsLeastMESRate I μ s q ρ := by
      intro q hq
      have hq' := (Finset.mem_filter.1 hq).2
      exact exists_least I μ s q hr (hμ q) hq'.2
    let f : P → ℝ := fun q => if h : q ∈ Pur then Classical.choose (hex q h) else 0
    have hf : ∀ q (h : q ∈ Pur), IsLeastMESRate I μ s q (f q) := by
      intro q h
      simp only [f, dif_pos h]
      exact Classical.choose_spec (hex q h)
    obtain ⟨p₁, hp₁P, hp₁min⟩ := Finset.exists_min_image Pur f hne
    set Pmin := Pur.filter (fun q => f q = f p₁) with hPmin
    have hne' : Pmin.Nonempty := ⟨p₁, Finset.mem_filter.2 ⟨hp₁P, rfl⟩⟩
    obtain ⟨p, hpPmin, hpmax⟩ := Finset.exists_max_image Pmin I.cost hne'
    have hpP : p ∈ Pur := (Finset.mem_filter.1 hpPmin).1
    have hpval : f p = f p₁ := (Finset.mem_filter.1 hpPmin).2
    have hpur : MESPurchasable I s p := (Finset.mem_filter.1 hpP).2
    have hsel : MESSelectsLarge I μ s p (f p) := by
      refine ⟨⟨hpur, hf p hpP, ?_⟩, ?_⟩
      · intro q σ hq hσ
        have hqP : q ∈ Pur := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩
        rw [← least_unique I μ s q (hf q hqP) hσ, hpval]
        exact hp₁min q hqP
      · intro q σ hq hσ heq
        have hqP : q ∈ Pur := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩
        have hfq : f q = σ := least_unique I μ s q (hf q hqP) hσ
        apply hpmax q
        refine Finset.mem_filter.2 ⟨hqP, ?_⟩
        rw [hfq, ← heq, hpval]
    set t := mesNext I μ s p (f p) with ht
    have hrt := (step_inv I μ s p (f p) hsel.1 hr).2
    have hcard : (Finset.univ \ t.chosen).card < k := by
      rw [← hk]
      apply Finset.card_lt_card
      have hsub : Finset.univ \ t.chosen ⊆ Finset.univ \ s.chosen := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
        intro hxs
        exact hx (Finset.mem_insert_of_mem hxs)
      refine Finset.ssubset_iff_subset_ne.2 ⟨hsub, ?_⟩
      intro heq
      have hp1 : p ∈ Finset.univ \ s.chosen := by simp [hpur.1]
      rw [← heq] at hp1
      simp [ht, mesNext] at hp1
    obtain ⟨u, hrun, hu⟩ := ih _ hcard t rfl hrt
    exact ⟨u, LargeTieMESRun.step s t u p (f p) hsel rfl hrun, hu⟩

theorem large_run_is_run (I : Instance n P) (μ : P → ℝ) {s u : MESState n P}
    (h : LargeTieMESRun I μ s u) : MESRun I μ s u := by
  induction h with
  | refl s => exact MESRun.refl s
  | step s t u p ρ hsel ht _ ih => exact MESRun.step s t u p ρ hsel.1 ht ih

end MESLargeExist
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (P₀ : Finset P)
    (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∃ Pstar, IsLargeTieMESOutcome I μ P₀ b Pstar) ∧
    ∀ Pstar, IsLargeTieMESOutcome I μ P₀ b Pstar → IsMESOutcome I μ P₀ b Pstar := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hrun, hu⟩ :=
      MixedPB.MESLargeExist.exists_terminal_large_run I μ hμ _ ⟨P₀, b⟩ rfl hb
    exact ⟨u.chosen, u, hrun, hu, rfl⟩
  · rintro Pstar ⟨u, hrun, hu, rfl⟩
    exact ⟨u, MixedPB.MESLargeExist.large_run_is_run I μ hrun, hu, rfl⟩
