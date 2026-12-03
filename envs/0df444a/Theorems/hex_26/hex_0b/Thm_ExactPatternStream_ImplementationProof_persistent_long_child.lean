-- Prove2me | Theorems.hex_26.hex_0b.Thm_ExactPatternStream_ImplementationProof_persistent_long_child
-- name    : ExactPatternStream.ImplementationProof.persistent_long_child
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:36:02.498768+00:00
-- url     : https://prove2.me/theorems/260bb6d0-8ba1-56c9-8c3d-e6864b0fe17f
-- title:
--   A parked long-key row retains the updated hash, count and annotation
-- statement:
--   Let $P$ and $T$ have lengths $1\le m\le n\le2m$ with $n\ge3$, over an alphabet of size $\sigma\le n^k$. Fix the hierarchy seed and a word width $w\ge2(64(k+1)+33)\ell(n)$, where $\ell$ is the integer logarithmic length used by the implementation. Choose a live nonfinal level, either expanded parse stream, and a valid position in it. A packed long-key row initially represents the children preceding that position, with matching projection seed, counter stack, header fields and annotation state. Under the row’s register, separation and address conditions, the child routine implements
--
--   $$
--   (X,C_r,A_r)\longmapsto(Xx,C_{r+1},A_{r+1}),
--   $$
--
--   where $r$ is the slot in the group, $x$ is its next child, $C$ is the balanced counter state, and $A$ folds the group annotation over its prefix. The resulting state is represented in the same RAM record. The routine preserves the stream cursors and confines writes to the specified working cells in arbitrary surrounding code.
-- source:
--   Derived word-RAM implementation lemma for P. Gawrychowski, W. Janczewski, C. Jin and J. Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). The instruction addresses and register conventions are specific to the accompanying Lean formalization, InProgress/Stage/LongPersistentChild.lean, lines 87–201, persistent_long_child.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open CounterProof DynBrooks MachineProof SoundProof PackedRAM CompletenessProof HashProof GroupReader

theorem ExactPatternStream.ImplementationProof.persistent_long_child {σ w exponent base start save : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (short : T.length≤2*P.length)
    (hn : 3≤ T.length) (alphabet : σ≤ T.length^exponent) (word : 2*(64*(exponent+1)+33)*ell T.length≤ w)
    (j : ℕ) (live : j< topIndex (seededBuild P T seed)) (pre post : Program) (ω : ℕ→BitVec w)
    (low : 60≤ save) (safe : save+48≤ base) :
    PersistentLongChild P T seed j pre post ω base start save := by sorry
