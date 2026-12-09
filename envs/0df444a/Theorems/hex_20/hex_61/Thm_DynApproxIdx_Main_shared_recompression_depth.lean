-- Prove2me | Theorems.hex_20.hex_61.Thm_DynApproxIdx_Main_shared_recompression_depth
-- name    : DynApproxIdx.Main.shared_recompression_depth
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:51:50.090009+00:00
-- url     : https://prove2.me/theorems/20614e32-2922-57d7-a5a7-82f66ae1bea7
-- title:
--   Spelling preservation and a simultaneous depth bound for randomized recompression
-- statement:
--   A family of strings shares one uniform partition of its run symbols at each round. Each resulting parse spells its original string. The probability that some string still has two or more symbols after r independent rounds is at most (3/4)^r times the initial sum of the numbers of adjacent boundaries.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5, run compression and randomized half compression.

import Definitions.hex_94.hex_46.Def_DynApproxIdx_Main_SharedRecompression

namespace DynApproxIdx.Main

/-- A shared run/half recompression round preserves the spelling of every word.
After r independent rounds, the probability that any word still needs another
round is at most (3/4)^r times the original total number of adjacent boundaries. -/
theorem shared_recompression_depth (f : ParseForest) (r : ℕ) :
    (∀ S : Finset ParseSymbol,
      (nextForest f S).map (List.flatMap ParseSymbol.spell) = f.map (List.flatMap ParseSymbol.spell)) ∧
    depthTail r f ≤ (3/4 : ℚ)^r * forestEdges f := by sorry

end DynApproxIdx.Main
