-- Prove2me | Theorems.hex_38.hex_85.Thm_ExactPatternStream_ImplementationProof_physical_row_call_sites
-- name    : ExactPatternStream.ImplementationProof.physical_row_call_sites
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:56:35.700647+00:00
-- url     : https://prove2.me/theorems/3885599e-8efa-5d94-b1e6-d474e8df7821
-- title:
--   Both scanner copies contain the relocated group kernel and timing accumulator
-- statement:
--   Let $Q$ be the fixed counted streaming program, $e_P$ the pattern scanner’s row entry, and $e_T$ the text scanner’s row entry. At each entrance $e\in\{e_P,e_T\}$, the program contains the normalized group code with the prescribed short and long callbacks, followed by the eight-instruction timing accumulator at
--   $$
--   e_{\mathrm{acc}}=e+8490 .
--   $$
--   This checks instruction placement for both copies in the very same program. A local correctness result for either evaluator can therefore be applied during pattern training and during text scanning.
-- source:
--   Derived word-RAM implementation lemma for Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Accompanying Lean formalization, InProgress/Stage/CountedPhysicalSites.lean, lines 43–48.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof SeedRow OnlineReport

theorem ExactPatternStream.ImplementationProof.physical_row_call_sites :
    (PatternNormalizedAt countedPhysicalProgram physicalPatternEntry physicalShortRow physicalLongRow ∧
      NormalizedCodeAt countedPhysicalProgram (physicalPatternEntry+8490) (textAccumulateCode (physicalPatternEntry+8490))) ∧
    (PatternNormalizedAt countedPhysicalProgram physicalTextEntry physicalShortRow physicalLongRow ∧
      NormalizedCodeAt countedPhysicalProgram (physicalTextEntry+8490) (textAccumulateCode (physicalTextEntry+8490))) := by sorry
