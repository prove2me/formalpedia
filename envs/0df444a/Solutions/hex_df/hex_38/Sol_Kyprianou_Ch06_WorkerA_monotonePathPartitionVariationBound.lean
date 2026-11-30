-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.monotonePathPartitionVariationBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:22:04.751621+00:00
-- url     : https://prove2.me/submissions/0e9ac131-bbf8-45fa-b1fe-ca93d46aea05

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Tactic.Linarith
open MeasureTheory Filter
open scoped NNReal BigOperators
set_option autoImplicit false

/-- A monotone real path has bounded variation on every compact interval. -/
theorem solution (f : NNReal → Real) (hf : Monotone f) :
    ∀ T : NNReal, ∃ C : Real, 0 ≤ C ∧
      ∀ (n : Nat) (times : Fin (n+1) → NNReal),
        StrictMono times → times (Fin.last n) ≤ T →
        (∑ i : Fin n, |f (times i.succ) - f (times i.castSucc)|) ≤ C := by
  intro T
  refine ⟨f T - f 0,sub_nonneg.mpr (hf bot_le),?_⟩
  intro n times hm hT
  have hnon (i : Fin n) : 0 ≤ f (times i.succ) - f (times i.castSucc) :=
    sub_nonneg.mpr (hf (hm.monotone (Fin.castSucc_le_succ i)))
  simp_rw [abs_of_nonneg (hnon _)]
  rw [Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ (fun i : Fin (n+1) => f (times i))
  have h2 := Fin.sum_univ_castSucc (fun i : Fin (n+1) => f (times i))
  have hl := hf hT
  have h0 := hf (show 0 ≤ times 0 from bot_le)
  linarith
