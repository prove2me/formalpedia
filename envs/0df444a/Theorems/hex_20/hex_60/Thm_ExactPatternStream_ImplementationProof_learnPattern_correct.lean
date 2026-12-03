-- Prove2me | Theorems.hex_20.hex_60.Thm_ExactPatternStream_ImplementationProof_learnPattern_correct
-- name    : ExactPatternStream.ImplementationProof.learnPattern_correct
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:45:54.228895+00:00
-- url     : https://prove2.me/theorems/20602173-676d-5a10-bcc4-aff2c4c98618
-- title:
--   Pattern training recovers the frozen seeded hierarchy
-- statement:
--   Let $P,T$ have lengths $1\le m\le n\le 2m$ over a finite alphabet. Fix any hierarchy seed $s$, any modulus $p$ and any residual evaluation point $a\in\mathbb Z/p\mathbb Z$. Reading the raw events of $P$, with $n$ known, returns the same learned pattern as taking the level-zero view of the seeded hierarchy built from $(P,T)$:
--   $$
--   \operatorname{learnPattern}(s,a,n,\operatorname{raw}(P))
--   =\operatorname{learnedView}(a,\operatorname{seededBuild}(P,T,s),0).
--   $$
--   The result identifies the lower-level text readers, terminal symbol, terminal count and residual digest that the text scan will use.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission 1330, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage/OnlinePatternCorrect.lean, lines 98–114, learnPattern_correct.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open OnlineReport CompletenessProof SoundProof

theorem ExactPatternStream.ImplementationProof.learnPattern_correct {σ p : ℕ} (P T : List (Fin σ)) (ω : Seeds σ P.length) (a : ZMod p)
    (hm : 1≤ P.length) (hmn : P.length≤ T.length) (hn : T.length≤2*P.length) :
    learnPattern ω a T.length (rawEvents P)=learnedView a (seededBuild P T ω) 0 := by sorry
