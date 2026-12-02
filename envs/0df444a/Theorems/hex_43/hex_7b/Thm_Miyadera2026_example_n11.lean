-- Prove2me | Theorems.hex_43.hex_7b.Thm_Miyadera2026_example_n11
-- name    : Miyadera2026.example_n11
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T15:32:45.230376+00:00
-- url     : https://prove2.me/theorems/437b64a6-a1bd-5373-8fa2-1ce71c6e97e3
-- title:
--   Example 4.2 and the n = 11 data
-- statement:
--   For $n=11$: $(W_i(11))_i=(200,92,-52,100,64,8,64,100,-52,92,200)$; there are $144$ keys with both habits; the numbers of these keys answering question $i$ with true are $98,83,67,83,80,74,80,83,67,83,98$; and the strategy $TTFTTTTTFTT$ is the unique optimal strategy for the original puzzle.
-- source:
--   R. Miyadera, A habit of a teacher: an exact formula for a weighted version and a computer-assisted proof of the original puzzle, arXiv:2612.00079v1 (2026), Example 4.2 and Section 1

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib

namespace Miyadera2026
open Finset Matrix

theorem example_n11 :
    (List.finRange 11).map (W 11) = [200, 92, -52, 100, 64, 8, 64, 100, -52, 92, 200] ∧
    (keys 11).card = 144 ∧
    (List.finRange 11).map (fun i => ((keys 11).filter (fun ε => ε i = true)).card) =
      [98, 83, 67, 83, 80, 74, 80, 83, 67, 83, 98] ∧
    IsUniqueOptimal (fun _ => 1) 11 (pattern 11) := by sorry

end Miyadera2026
