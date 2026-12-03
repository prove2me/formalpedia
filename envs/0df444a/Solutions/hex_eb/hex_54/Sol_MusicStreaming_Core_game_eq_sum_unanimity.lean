-- Prove2me | solution 1 for MusicStreaming.Core.game_eq_sum_unanimity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:59:09.508126+00:00
-- url     : https://prove2.me/submissions/809b8fbb-a973-4743-83eb-6b57bf510c4c

import Mathlib
import Definitions.hex_9f.hex_01.Def_MonotonicSolutions_StrongMono_Unanimity
import Definitions.hex_c1.hex_64.Def_MusicStreaming_Core_Setting

open scoped BigOperators

theorem solution {n : ℕ} (t : MusicStreaming.Axioms.Problem n) (S : Finset (Fin n)) :
    MusicStreaming.Core.game t S =
      ∑ R ∈ Finset.univ.powerset.filter (fun R => R.Nonempty),
        ((t.support.filter (fun j => MusicStreaming.Axioms.listened t j = R)).card : ℝ) *
          MonotonicSolutions.StrongMono.unanimity R S := by
  classical
  have hnonempty : ∀ j ∈ t.support, (MusicStreaming.Axioms.listened t j).Nonempty := by
    intro j hj
    by_contra h
    have hz : t j = 0 := by
      funext i
      apply Nat.eq_zero_of_not_pos
      intro hi
      apply h
      refine ⟨i, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    exact (Finsupp.mem_support_iff.mp hj) hz
  have hmaps : ∀ j ∈ t.support,
      MusicStreaming.Axioms.listened t j ∈
        Finset.univ.powerset.filter (fun R : Finset (Fin n) => R.Nonempty) := by
    intro j hj
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hnonempty j hj⟩
  have hfib := Finset.sum_fiberwise_of_maps_to'
    (s := t.support)
    (t := Finset.univ.powerset.filter (fun R : Finset (Fin n) => R.Nonempty))
    (g := MusicStreaming.Axioms.listened t) hmaps
    (fun R => MonotonicSolutions.StrongMono.unanimity R S)
  have hsum :
      (∑ j ∈ t.support,
        MonotonicSolutions.StrongMono.unanimity (MusicStreaming.Axioms.listened t j) S) =
      MusicStreaming.Core.game t S := by
    unfold MonotonicSolutions.StrongMono.unanimity MusicStreaming.Core.game
    rw [← Finset.sum_filter]
    simp
  calc
    MusicStreaming.Core.game t S =
        ∑ j ∈ t.support,
          MonotonicSolutions.StrongMono.unanimity (MusicStreaming.Axioms.listened t j) S :=
      hsum.symm
    _ = _ := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using hfib.symm
