-- Prove2me | Theorems.hex_23.hex_b1.Thm_ExactPatternStream_HashProof_protected_long_digest
-- name    : ExactPatternStream.HashProof.protected_long_digest
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:36:02.717302+00:00
-- url     : https://prove2.me/theorems/23b1aae2-eb71-588b-b921-cfaf4b0518e4
-- title:
--   Finishing a parked long-key hash preserves the caller registers
-- statement:
--   Let a parked projection record contain the state for a group of labels $X$ and its hash seed $s$. Assume the key has the prescribed length $L>b$, the $b$-bit hash fits a word, the projection area fits its addresses, and a 48-word save area beginning at $B\ge60$ ends before the heap. In any surrounding program the finalizer at entry $e$ reaches
--
--   $$
--   \operatorname{pc}(z)=e+896,\qquad z[41]=\operatorname{word}\bigl(H_s(\operatorname{key}(X))\bigr).
--   $$
--
--   Registers $0$ through $40$ retain their entry values, and the save area retains a copy of the original 48 registers. Stream cursors and heap bits outside the projection frames are preserved. Every write is charged to the save area or the projection cells. This allows the balanced counter to use the same calling convention immediately after hashing.
-- source:
--   Derived word-RAM implementation lemma for P. Gawrychowski, W. Janczewski, C. Jin and J. Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). The instruction addresses and register conventions are specific to the accompanying Lean formalization, InProgress/Stage/LongChildProtectedFinish.lean, lines 19–98, protected_long_digest.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.HashProof
open DynBrooks MachineProof PackedRAM ImplementationProof SoundProof

theorem ExactPatternStream.HashProof.protected_long_digest {w σ m i c base start save : ℕ} (pre post : Program)
    (ω : ℕ→BitVec w) (a : Config w) (pc : a.pc=pre.length) (low : 60≤ save) (safe : save+48≤ base)
    (xs : List Label) (x : Label) (args : LongChildArgs a σ m i c base start x)
    (fit : ChildProjectionFits w σ m i c base start) :
    let b:=hashB σ m
    let L:=(c+2)*levelBits σ m i
    let Q:=pre++longDigestCall save pre.length++post
    ∀ seed : HSeed L b,
    let row:=(List.ofFn seed).map (fun t=>(t.1.val,t.2.val))
    b< L → b≤ w → (keyOf σ m i xs).length=L →
    ParkedChild a σ m i c base start row xs →
    ∃ clocks,let z:=run Q ω a clocks
      z.pc=pre.length+896 ∧ (z.mem 41).toNat=(BitVec.ofBoolListBE (hashEval L b seed (keyOf σ m i xs))).toNat ∧
      z.input=a.input ∧ z.output=a.output ∧ z.coinPos=a.coinPos ∧
      (∀ l<41,z.mem l=a.mem l) ∧ (∀ l<48,z.mem (save+l)=a.mem l) ∧
      (∀ j,j< childProjectionFrames σ m i c start ∨ childProjectionEnd σ m i c start≤ j →
        readBit z.mem base j=readBit a.mem base j) ∧
      (∀ j,60≤ j → j< base → (j< save ∨ save+48≤ j) → z.mem j=a.mem j) ∧
      ∀ t≤ clocks,(run Q ω a t).written⊆a.written∪(Finset.Ico save (save+48)∪childProjectionCells w σ m i c base start) := by sorry
