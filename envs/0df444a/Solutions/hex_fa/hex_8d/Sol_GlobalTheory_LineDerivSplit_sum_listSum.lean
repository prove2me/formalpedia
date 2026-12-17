-- Prove2me | solution 1 for GlobalTheory.LineDerivSplit.sum_listSum
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:46:44.226132+00:00
-- url     : https://prove2.me/submissions/fb8e907a-5736-4fb1-9534-55387a5e007b

import Mathlib

open MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
noncomputable section

theorem solution {α ι : Type} [AddCommMonoid α] {m : ℕ} (l : List ι) (a : Fin m → ι → α) :
    ∑ j, (l.map (a j)).sum = (l.map fun i => ∑ j, a j i).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

