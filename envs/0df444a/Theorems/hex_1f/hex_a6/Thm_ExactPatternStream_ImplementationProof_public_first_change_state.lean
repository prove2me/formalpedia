-- Prove2me | Theorems.hex_1f.hex_a6.Thm_ExactPatternStream_ImplementationProof_public_first_change_state
-- name    : ExactPatternStream.ImplementationProof.public_first_change_state
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:48:46.824035+00:00
-- url     : https://prove2.me/theorems/1fa6603a-f71a-54e2-bdf0-4acec1077175
-- title:
--   Pattern training at the first change of symbol
-- statement:
--   Let $P$ and $T$ have lengths $1\le m\le n\le 2m$. Fix the hierarchy seeds and a residual fingerprint point. Suppose $P$ is nonconstant, write $x=P[0]$, and let
--   $$j=\min\{i:P[i]\ne x\}.$$
--   Starting with no learned rows, the pattern learner reads the first $j+1$ characters. At that point it has installed exactly the level-zero row of the seeded hierarchy. Its new top is at level one, with the width and head of that level, a zero digest, and $m+1$ units of remaining training budget. The conclusion includes $j=m-1$.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in InProgress/Stage/TrainingPrefixBoot.lean, line 24, public_first_change_state.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem ExactPatternStream.ImplementationProof.public_first_change_state {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (mn : P.length≤ T.length) (twice : T.length≤2*P.length)
    (nonconstant : P≠List.replicate P.length (P[0]'hm)) :
    let x:=P[0]'hm
    let j:=P.findIdx (fun t=> decide (t≠x))
    let B:=seededBuild P T seed
    let L:=lvl B 0
    let N:=lvl B 1
    let install:=canonicalRowInstaller seed T.length
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let row:=hierarchyRow L
    ((P.take (j+1)).map Fin.val).foldl (trainingTick install a) initial =
      .reading [(install row).1] [row] ⟨P.length+1,1,N.w,.symbol (patternHead N),(0,0)⟩ := by sorry
