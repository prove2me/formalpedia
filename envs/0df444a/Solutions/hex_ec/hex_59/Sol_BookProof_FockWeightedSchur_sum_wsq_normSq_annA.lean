-- Prove2me | solution 1 for BookProof.FockWeightedSchur.sum_wsq_normSq_annA
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:10:07.675099+00:00
-- url     : https://prove2.me/submissions/c009c7f4-66da-4aff-a846-2015971fcdb8

/- Adapted from leonardopedro/timepiece, commit 61595bc,
BookProof/ChapterFockWeightedSchurEsa.lean, sum_wsq_normSq_annA.
The supporting norm identity is proved in the original FockSchur definition module. -/
import Definitions.hex_d8.hex_60.Def_ChapterFockWeightedSchurEsaPromoted

open BookProof.FockSecondQuantization BookProof.FockSchur BookProof.FockWeightedSchur

private theorem weighted_sum_eq {w : ℕ → ℝ} {α : Conf} {S : Finset ℕ} (h : α.support ⊆ S) :
    wdeg w α = ∑ k ∈ S, w k ^ 2 * α k :=
  Finsupp.sum_of_support_subset α h _ (by simp)

theorem solution {w : ℕ → ℝ} {u : FockAlg} {L : Finset ℕ} (hL : modes u ⊆ L) :
    ∑ k ∈ L, w k ^ 2 * ‖toLp (annA k u)‖ ^ 2 =
      ∑ α ∈ u.support, wdeg w α * ‖u α‖ ^ 2 := by
  classical
  rw [Finset.sum_congr rfl (fun k _ => by rw [normSq_annA k u, Finset.mul_sum]),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hsub : α.support ⊆ L := fun i hi => hL (support_subset_modes hα hi)
  rw [weighted_sum_eq hsub, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

