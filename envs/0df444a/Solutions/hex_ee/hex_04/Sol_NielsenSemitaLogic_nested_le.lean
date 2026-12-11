-- Prove2me | solution 1 for NielsenSemitaLogic.nested_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:15:33.024457+00:00
-- url     : https://prove2.me/submissions/8d739dac-0d4e-444a-8d26-6d4f05d11c94

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover

open NielsenSemitaLogic

theorem solution {X : Type} (L : LevinCover X) {k j : ℕ} (h : k ≤ j) :
    L.stage k ⊆ L.stage j := by
  induction j, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ j _ ih => exact ih.trans (L.nested j)
