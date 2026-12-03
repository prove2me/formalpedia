-- Prove2me | Theorems.hex_3c.hex_30.Thm_ExactPatternStream_ImplementationProof_full_training_rows
-- name    : ExactPatternStream.ImplementationProof.full_training_rows
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:47:30.266906+00:00
-- url     : https://prove2.me/theorems/3c30b817-2802-580e-a05a-6bd0c406a0c0
-- title:
--   A complete pattern pass installs the canonical hierarchy rows
-- statement:
--   Fix a nonempty pattern $P$, a text $T$ with $|P|\le |T|\le2|P|$, the level seeds and a residual hash parameter $a$. Start with empty row storage and the initial guard probe, feed the symbols of $P$ to the training procedure and finish the training pass. If $h$ is the top level of the seeded parse, the stored list consists of exactly the rows for levels $0,\ldots,h-1$, in that order.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, section 9, Lemma 9.2, pp. 27–29 (PDF pp. 28–30). Derived implementation result in Stage.TrainingPrefixRows, declaration full_training_rows.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open OnlineReport SoundProof CompletenessProof Dispatch

theorem ExactPatternStream.ImplementationProof.full_training_rows {σ p : ℕ} (P T : List (Fin σ)) (seed : Seeds σ P.length)
    (a : ZMod p) (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) :
    let B := seededBuild P T seed
    let initial : TrainingState LaneMemory p := .reading [] [] ⟨P.length+2,0,1,.symbol .guard,(0,0)⟩
    let z := afterTraining ((P.map Fin.val).foldl (trainingTick (canonicalRowInstaller seed T.length) a) initial)
    z.rows=(List.range (topIndex B)).map (fun i=> hierarchyRow (lvl B i)) := by sorry
