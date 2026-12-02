-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailImageCountableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:43:02.22254+00:00
-- url     : https://prove2.me/submissions/96edf765-6c72-44fd-8274-562699cc49c8

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) (A : Set (NNReal × E)) (hA : A.Countable) :
    (Set.image (fun a : NNReal × E => (a.1 - s, a.2)) (A ∩ {a | s < a.1})).Countable := by
  exact (hA.mono Set.inter_subset_left).image _
