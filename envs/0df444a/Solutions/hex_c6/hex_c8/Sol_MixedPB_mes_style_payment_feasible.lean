-- Prove2me | solution 1 for MixedPB.mes_style_payment_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:27:31.201341+00:00
-- url     : https://prove2.me/submissions/830fe73d-1a6b-4864-9fa5-5a9915791d10

import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

namespace MixedPB.MSFeasLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma sum_update (I : Instance n P) (p : P) (a m : Fin n → ℝ) :
    ∑ i, (if i ∈ supporters I p then a i + m i else a i) =
      ∑ i, a i + ∑ i ∈ supporters I p, m i := by
  have : ∀ i, (if i ∈ supporters I p then a i + m i else a i) =
      a i + (if i ∈ supporters I p then m i else 0) := fun i => by split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]

lemma step_inv (I : Instance n P) (p : P) (s t : MESStyleState n P)
    (h : MESStyleStep I p s t) (hr : ∀ i, 0 ≤ s.remaining i) :
    (∀ i, 0 ≤ t.remaining i) ∧ (∀ i, s.paid i ≤ t.paid i) ∧
      ∑ i, t.paid i - ∑ i, s.paid i ≤ costSet I t.processed - costSet I s.processed := by
  obtain ⟨hp, hproc, hcase⟩ := h
  have hc : costSet I t.processed = costSet I s.processed + I.cost p := by
    rw [hproc, costSet, Finset.sum_insert hp, add_comm]; rfl
  rw [hc]
  rcases hcase with ⟨-, ρ, ⟨hρ0, hρsum⟩, hrem, hpaid⟩ | ⟨hlt, hrem, hpaid⟩
  · have hm0 : ∀ i, 0 ≤ min (s.remaining i) (ρ * I.cost p) := fun i =>
      le_min (hr i) (mul_nonneg hρ0 (I.cost_pos p).le)
    refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · rw [hrem]; simp only
      split_ifs
      · have := min_le_left (s.remaining i) (ρ * I.cost p); linarith
      · exact hr i
    · rw [hpaid]; simp only
      split_ifs
      · linarith [hm0 i]
      · exact le_rfl
    · rw [hpaid, sum_update I p s.paid (fun i => min (s.remaining i) (ρ * I.cost p))]
      simp only at hρsum
      rw [hρsum]; linarith
  · refine ⟨fun i => ?_, fun i => ?_, ?_⟩
    · rw [hrem]; simp only
      split_ifs
      · exact le_rfl
      · exact hr i
    · rw [hpaid]; simp only
      split_ifs
      · linarith [hr i]
      · exact le_rfl
    · rw [hpaid, sum_update I p s.paid s.remaining]
      linarith

lemma run_inv (I : Instance n P) (s u : MESStyleState n P) (h : MESStyleRun I s u)
    (hr : ∀ i, 0 ≤ s.remaining i) :
    (∀ i, 0 ≤ u.remaining i) ∧ (∀ i, s.paid i ≤ u.paid i) ∧
      ∑ i, u.paid i - ∑ i, s.paid i ≤ costSet I u.processed - costSet I s.processed := by
  induction h with
  | refl s => exact ⟨hr, fun _ => le_rfl, by simp⟩
  | step s t u p hst hrest ih =>
    obtain ⟨h1, h2, h3⟩ := step_inv I p s t hst hr
    obtain ⟨a1, a2, a3⟩ := ih h1
    exact ⟨a1, fun i => (h2 i).trans (a2 i), by linarith⟩

end MixedPB.MSFeasLemma

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_MES : ℝ) (hB : 0 ≤ B_MES) (P₀ : Finset P) (π : Fin n → ℝ)
    (h : IsMESStylePayment I B_MES P₀ π) : PaymentFeasible I P₀ π := by
  obtain ⟨u, hrun, hproc, rfl⟩ := h
  obtain ⟨-, h2, h3⟩ := MixedPB.MSFeasLemma.run_inv I _ u hrun
    (fun _ => div_nonneg hB (Nat.cast_nonneg n))
  simp only [mesStyleStart] at h2 h3
  refine ⟨h2, ?_⟩
  rw [hproc] at h3
  simpa [costSet] using h3
