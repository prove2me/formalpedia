-- Prove2me | solution 1 for MixedPB.least_mes_rate_antitone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:50:10.997944+00:00
-- url     : https://prove2.me/submissions/c62b2e8c-a7f2-49f1-96dc-979c76fa9bd7

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB
namespace LRLemma

open scoped BigOperators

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

end LRLemma
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (s s' : MESState n P) (p : P)
    (hr : ∀ i, 0 ≤ s.remaining i) (hle : ∀ i, s'.remaining i ≤ s.remaining i)
    (σ ρ : ℝ) (hσ : IsLeastMESRate I μ s p σ) (hρ : MESRate I μ s' p ρ) : σ ≤ ρ := by
  obtain ⟨hρ0, hρsum⟩ := hρ
  have hf : I.cost p ≤ ∑ i ∈ supporters I p, min (s.remaining i) (ρ * μ p) := by
    rw [← hρsum]
    exact Finset.sum_le_sum fun i _ => min_le_min_right _ (hle i)
  obtain ⟨ρ0, hle0, hrate⟩ := MixedPB.LRLemma.core_exists_rate_le I μ s p ρ hρ0 hr hf
  exact (hσ.2 ρ0 hrate).trans hle0
