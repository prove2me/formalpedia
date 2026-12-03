-- Prove2me | Theorems.hex_1d.hex_61.Thm_ExactPatternStream_ImplementationProof_public_trained_bootstrap_sites
-- name    : ExactPatternStream.ImplementationProof.public_trained_bootstrap_sites
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T22:00:41.579706+00:00
-- url     : https://prove2.me/theorems/1d61f77b-8e31-5d91-bef3-00ebc6e4fff7
-- title:
--   The trained pattern loop places its bootstrap, return jump and text suffix
-- statement:
--   In the public trained pattern program $Q$, choose any no-change address, sweep code, text code and optional raw exit. If $e=3312+|\mathrm{sweep}|+2858+4$, then for $0\le i<199$ the instruction at $e+i$ is instruction $i$ of the bootstrap at $e$. Immediately afterward,
--   $$
--   Q[e+199]=\mathrm{jump}(3310),\qquad Q[3310]=\mathrm{read}(18).
--   $$
--   For every $i\ge0$, lookup at $e+200+i$ in $Q$ equals lookup at $i$ in the supplied text code, including when that lookup is outside the code.
-- source:
--   Derived word-RAM implementation lemma for Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Accompanying Lean formalization, InProgress/Stage/PublicPatternLoopLayout.lean, lines 67–83.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem ExactPatternStream.ImplementationProof.public_trained_bootstrap_sites (noChange : ℕ) (sweep text : Program) (rawExit : Option ℕ := none) :
    let setup:=(3312+sweep.length)+2858+4
    let Q:=publicTrainedLoop noChange sweep text rawExit
    (∀ i<199,Q[setup+i]?=(patternBootstrapCode setup)[i]?) ∧
      Q[setup+199]?=some (.jmp 3310) ∧ Q[3310]?=some (.read 18) ∧
      ∀ i,Q[(setup+200)+i]?=text[i]? := by sorry
