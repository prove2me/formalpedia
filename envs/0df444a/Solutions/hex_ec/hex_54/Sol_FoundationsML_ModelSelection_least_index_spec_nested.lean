-- Prove2me | solution 1 for FoundationsML.ModelSelection.least_index_spec_nested
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:54:16.482047+00:00
-- url     : https://prove2.me/submissions/8408272b-fdcc-4966-8b7d-b7508970d0a7

import Mathlib
import Definitions.hex_92.hex_13.Def_FoundationsML_ModelSelection_LeastIndex

open FoundationsML.ModelSelection in
theorem solution {X Y : Type*} (Hk : ℕ → Set (X → Y))
    (hNested : ∀ k, 1 ≤ k → Hk k ⊆ Hk (k + 1)) (h : X → Y) (hh : ∃ k, 1 ≤ k ∧ h ∈ Hk k) :
    1 ≤ LeastIndex Hk h ∧ h ∈ Hk (LeastIndex Hk h) ∧
    (∀ k, 1 ≤ k → h ∈ Hk k → LeastIndex Hk h ≤ k) ∧
    (∀ j, LeastIndex Hk h ≤ j → h ∈ Hk j) := by
  have hspec : 1 ≤ LeastIndex Hk h ∧ h ∈ Hk (LeastIndex Hk h) :=
    Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ h ∈ Hk k}) hh
  refine ⟨hspec.1, hspec.2, fun k hk hhk => Nat.sInf_le ⟨hk, hhk⟩, ?_⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact hspec.2
  | succ n hn ih => exact hNested n (le_trans hspec.1 hn) ih
