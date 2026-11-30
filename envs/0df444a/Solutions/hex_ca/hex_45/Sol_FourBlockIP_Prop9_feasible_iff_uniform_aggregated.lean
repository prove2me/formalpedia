-- Prove2me | solution 1 for FourBlockIP.Prop9.feasible_iff_uniform_aggregated
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:04:34.918285+00:00
-- url     : https://prove2.me/submissions/8254edf3-6f26-4b20-8278-80d08f43b7f2

import Mathlib
import Definitions.hex_4e.hex_b3.Def_FourBlockIP_FPT_Data

open FourBlockIP.FPT in
theorem solution (I : Instance) (B : Matrix (Fin I.r) (Fin I.t) ℤ)
    (hB : ∀ i, I.B i = B) (x : Var I → ℤ) :
    Feasible I x ↔
      ∃ z : Fin I.t → ℤ, (∀ j, z j = ∑ i, x (.inr (i, j))) ∧
        (∀ a, (∑ j, I.A0 a j * x (.inl j)) + (∑ j, B a j * z j) = I.b0 a) ∧
        (∀ j, (∑ i, I.l (.inr (i, j))) ≤ z j ∧ z j ≤ ∑ i, I.u (.inr (i, j))) ∧
        (∀ i a, (∑ j, I.C i a j * x (.inl j)) + (∑ j, I.D i a j * x (.inr (i, j))) = I.bi i a) ∧
        (∀ j, I.l j ≤ x j ∧ x j ≤ I.u j) := by
  have key : ∀ a, (∑ i, ∑ j, I.B i a j * x (.inr (i, j))) =
      ∑ j, B a j * ∑ i, x (.inr (i, j)) := by
    intro a
    simp_rw [hB, Finset.mul_sum]
    exact Finset.sum_comm
  constructor
  · rintro ⟨h0, hloc, hbd⟩
    refine ⟨fun j => ∑ i, x (.inr (i, j)), fun j => rfl, fun a => ?_, fun j => ?_, hloc, hbd⟩
    · rw [← key a]; exact h0 a
    · exact ⟨Finset.sum_le_sum fun i _ => (hbd _).1, Finset.sum_le_sum fun i _ => (hbd _).2⟩
  · rintro ⟨z, hz, h0, -, hloc, hbd⟩
    refine ⟨fun a => ?_, hloc, hbd⟩
    rw [key a, ← h0 a]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hz j]
