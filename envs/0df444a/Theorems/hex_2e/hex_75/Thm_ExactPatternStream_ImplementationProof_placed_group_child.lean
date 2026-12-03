-- Prove2me | Theorems.hex_2e.hex_75.Thm_ExactPatternStream_ImplementationProof_placed_group_child
-- name    : ExactPatternStream.ImplementationProof.placed_group_child
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:47:38.761409+00:00
-- url     : https://prove2.me/theorems/2e750b14-e127-5c29-8cf1-836d584fecaa
-- title:
--   A relocated group evaluator implements one actual hierarchy child
-- statement:
--   Take a nonfinal level $i<h$ with $h$ at most the learned height of the seeded hierarchy of a pattern and text of lengths $1\le m\le n\le2m$, $n\ge3$. The alphabet has size $\sigma\le n^k$ and the word width is at least $2(64(k+1)+33)\ell(n)$. For either the pattern or text parse, select a valid child at this level and the actual next-level parent sequence. Suppose the short and long bodies are placed at the normalized group site, with the prescribed bounds for the packed row, its opening and the arena up to height $h$. From a correctly represented row the code implements the child transition and returns at
--
--   $$
--   \operatorname{pc}_{\rm return}=e+8490,\qquad
--   (\text{padding},\text{kept parent})=(\text{hierarchy padding},\text{hierarchy kept parent}).
--   $$
--
--   The row then represents the next child ordinal. When present, the parent is returned together with its activity bit. The run preserves the required caller state and respects its arena.
-- source:
--   Derived word-RAM implementation lemma for Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Accompanying Lean formalization, InProgress/Stage/CountedCompleteMachine.lean, lines 15–61.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof SeedRow OnlineReport MeasureTheory MainProof

theorem ExactPatternStream.ImplementationProof.placed_group_child {σ w k i h entry : ℕ} (P T : List (Fin σ)) (s : Seeds σ P.length)
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length) (hn : 3≤ T.length)
    (alpha : σ≤ T.length^k) (wide : 2*(64*(k+1)+33)*ell T.length≤ w)
    (hi : i< h) (live : h≤ topIndex (seededBuild P T s)) (Q : Program) (ω : Tape w)
    (sites : PatternNormalizedAt Q entry physicalShortRow physicalLongRow) :
    let B:=seededBuild P T s
    let L:=lvl B i
    let D:=lvl B (i+1)
    let base:=promotionHeapBase w σ P.length
    let start:=trainedPayloadStart σ P.length T.length B i
    let arena:=trainedParentArena w σ P.length T.length B h
    CountedChildBounds w σ P.length T.length i base start L arena →
    GroupOpenBounds w σ P.length T.length base start L arena →
    ∀ (S : List ParseTree) (A : List Bool) (parents : List ParseTree),
      ((S=L.P ∧ A=L.AP ∧ parents=D.P) ∨ (S=L.T ∧ A=L.AT ∧ parents=D.T)) →
    ∀ (j : ℕ) (valid : j< S.length),
      GroupChildKernelAt s Q ω T.length base i start entry (entry+8490) L S A parents j valid arena := by sorry
