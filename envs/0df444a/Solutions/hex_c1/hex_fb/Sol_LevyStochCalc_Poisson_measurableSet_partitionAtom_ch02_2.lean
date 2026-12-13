-- Prove2me | solution 2 for LevyStochCalc.Poisson.measurableSet_partitionAtom_ch02
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:31.07858+00:00
-- url     : https://prove2.me/submissions/68ba2540-9581-4da0-b452-920d17e04051

import Mathlib
import Definitions.hex_01.hex_a9.Def_Kyprianou_Ch02_PartitionAtomV2
open MeasureTheory
set_option autoImplicit false
open LevyStochCalc.Poisson
universe u
variable {𝓨 : Type u} [MeasurableSpace 𝓨] {n : ℕ} {C : Fin n → Set 𝓨}
theorem solution (hC : ∀ i, MeasurableSet (C i)) (S : Finset (Fin n)) :
    MeasurableSet (partitionAtom C S) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold partitionAtom; first | fun_prop | continuity | measurability | simp_all | aesop)
