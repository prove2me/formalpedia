-- Prove2me | Theorems.hex_07.hex_4d.Thm_ExactPatternStream_ImplementationProof_public_prefix_lock_handoff
-- name    : ExactPatternStream.ImplementationProof.public_prefix_lock_handoff
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:48:45.855967+00:00
-- url     : https://prove2.me/theorems/074dd223-6c55-56ea-9be8-8a57af76beaf
-- title:
--   A lock reached by a pattern prefix has a valid machine handoff
-- statement:
--   Let a pattern and text over a finite alphabet have lengths $1\le m\le n\le2m$. Fix the hierarchy seeds, a residual field element of nonzero modulus, a program, word width, tape and two addresses for a lock callback and its dispatcher. Assume the machine implements its lock handoff for a live level with the prescribed data, bounds and sampler cursor. Then the same handoff applies when the current state has been reached by training on an actual pattern prefix and the next character triggers a lock.
--
--   $$
--   \text{live-level handoff}\quad\Longrightarrow\quad\text{handoff at every reachable locking prefix}.
--   $$
--
--   From the encoded row and callback state, the program transfers to the dispatcher with correct successor probe, row contents and sampler cursor. It preserves the required counters and stream state, and satisfies the specified arena and intermediate space bounds.
-- source:
--   Derived word-RAM implementation lemma for Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Accompanying Lean formalization, InProgress/Stage/AlternatePublicLock.lean, lines 42–55.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof HashProof SoundProof OnlineReport SeedRow MeasureTheory

theorem ExactPatternStream.ImplementationProof.public_prefix_lock_handoff {σ w pr : ℕ} [NeZero pr] {P T : List (Fin σ)}
    (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    {Q : Program} {callback dispatch K : ℕ} {ω : Tape w} {s : Seeds σ P.length × ZMod pr}
    (gate : PublicLockHandoff P T Q callback dispatch K ω s) :
    PublicPrefixLockHandoff P T Q callback dispatch K ω s := by sorry
