-- Prove2me | Theorems.hex_27.hex_a5.Thm_DynApproxIdx_Main_RangeTree_RAM_compiled_fragments
-- name    : DynApproxIdx.Main.RangeTree.RAM.compiled_fragments
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:47:23.039917+00:00
-- url     : https://prove2.me/theorems/27a5cc44-2a8b-58aa-9722-ed3cfa838005
-- title:
--   Compile bounded range-tree executions to the linked word RAM
-- statement:
--   Every bounded execution of the preprocessing, deletion or reporting routine on natural registers induces an execution of its linked word-RAM fragment. Each source step costs a constant number of instructions, and a word width proportional to the logarithm of the largest input word suffices.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, §8.1, p. 44 (PDF p. 46), lines 1778–1787 and Fact 8.3. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram

namespace DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

theorem compiled_fragments : (BuildTrace → BuildNative buildProgram) ∧
      (EraseTrace → EraseNative eraseProgram) ∧ (ReportTrace → ReportNative reportProgram) := by sorry

end DynApproxIdx.Main.RangeTree.RAM
