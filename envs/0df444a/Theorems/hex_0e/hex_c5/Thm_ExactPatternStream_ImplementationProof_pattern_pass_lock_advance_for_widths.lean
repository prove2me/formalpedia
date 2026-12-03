-- Prove2me | Theorems.hex_0e.hex_c5.Thm_ExactPatternStream_ImplementationProof_pattern_pass_lock_advance_for_widths
-- name    : ExactPatternStream.ImplementationProof.pattern_pass_lock_advance_for_widths
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:36:06.992926+00:00
-- url     : https://prove2.me/theorems/0ec5b26e-486c-5be0-be27-dd4af422363a
-- title:
--   Public pattern callback at a positive level lock
-- statement:
--   Let $P,T$ be the pattern and text, with lengths $1\le m\le n\le 2m$, $n\ge 3$, over an alphabet of size $\sigma\le n^k$. The machine uses words of $w=c_w\ell(n)$ bits.
--
--   For each sufficiently large width multiplier, choose one space constant. The sampler has a uniform joint seed law. Almost surely, whenever a positive nonterminal level locks on the prescribed incoming label and the stored rows, probe and tape cursor describe that level, the pattern callback advances to the next level with the expected sampled state and bounded space.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage.PatternPassAdvance, declaration pattern_pass_lock_advance_for_widths.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof PackedRAM CounterProof SoundProof OnlineReport HashProof SeedRow MeasureTheory

theorem ExactPatternStream.ImplementationProof.pattern_pass_lock_advance_for_widths (k : ℕ) :
    ∃ W : ℕ, ∀ cw, W≤ cw → ∃ K, PatternPassAdvanceAt k cw K := by sorry
