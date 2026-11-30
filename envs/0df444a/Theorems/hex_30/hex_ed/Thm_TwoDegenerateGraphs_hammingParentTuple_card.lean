-- Prove2me | Theorems.hex_30.hex_ed.Thm_TwoDegenerateGraphs_hammingParentTuple_card
-- name    : TwoDegenerateGraphs.hammingParentTuple_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:42.805702+00:00
-- url     : https://prove2.me/theorems/30ed230d-c1e4-4ad0-86c5-4e2122337822
-- title:
--   TwoDegenerateGraphs.hammingParentTuple_card
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | CompactnessAndDegeneracy | external Lean 4.33.1 validation; bundle SHA256 86bc545d4a19897e327d6a4e4f158eea1a7dff6ffc50a29b8e2a28c393e047b3

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
set_option autoImplicit true
open TwoDegenerateGraphs
open Filter Finset SimpleGraph
open scoped Topology

theorem TwoDegenerateGraphs.hammingParentTuple_card (parentCount dimension : ℕ) :
    Fintype.card (Fin parentCount → HammingWord dimension) =
      2 ^ (dimension * parentCount) := by sorry
