-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdTailInterImageSubsetV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:45:38.26642+00:00
-- url     : https://prove2.me/submissions/31a7dd0d-6d02-4d33-8a21-14d1428d3874

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (E : Type) (s : NNReal) (A : Set (NNReal × E)) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) (A ∩ {a | s < a.1}) ⊆ Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} := by
  exact Set.image_mono Set.inter_subset_right
