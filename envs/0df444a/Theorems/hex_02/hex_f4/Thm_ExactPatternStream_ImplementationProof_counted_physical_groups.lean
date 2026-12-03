-- Prove2me | Theorems.hex_02.hex_f4.Thm_ExactPatternStream_ImplementationProof_counted_physical_groups
-- name    : ExactPatternStream.ImplementationProof.counted_physical_groups
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:35:51.711573+00:00
-- url     : https://prove2.me/theorems/02f4acda-c0ec-5aa8-87e0-1541853ac05b
-- title:
--   Both scanner phases implement the same packed group transition
-- statement:
--   For each polynomial alphabet exponent $k$ there is a multiplier $W$. For every $c_w\ge W$, every nonconstant pattern and text of lengths $1\le m\le n\le2m$ with $n\ge3$ and $\sigma\le n^k$, every hierarchy seed and every tape of $w=c_w\ell(n)$-bit words, the fixed group code implements each admissible child transition. In the pattern phase it works at every level $i<h$ below the current learned height $h$. In the text phase it works below the final learned height. At either phase entry $e$ it gives
--
--   $$
--   \operatorname{pc}_{\rm return}=e+8490,\qquad (\text{padding},\text{optional parent})=(\text{hierarchy padding},\text{hierarchy parent}).
--   $$
--
--   The updated packed row represents the next child position and the run respects the charged arena for its phase and height. This is the local machine guarantee used when composing the two scans in Lemma 9.2.
-- source:
--   Derived word-RAM implementation lemma for P. Gawrychowski, W. Janczewski, C. Jin and J. Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). The instruction addresses and register conventions are specific to the accompanying Lean formalization, InProgress/Stage/CountedCompleteMachine.lean, lines 63–85, counted_physical_groups.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof SeedRow OnlineReport MeasureTheory MainProof

theorem ExactPatternStream.ImplementationProof.counted_physical_groups : CountedPhysicalGroups := by sorry
