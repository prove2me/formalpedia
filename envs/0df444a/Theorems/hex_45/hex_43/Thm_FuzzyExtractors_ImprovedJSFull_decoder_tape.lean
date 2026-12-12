-- Prove2me | Theorems.hex_45.hex_43.Thm_FuzzyExtractors_ImprovedJSFull_decoder_tape
-- name    : FuzzyExtractors.ImprovedJSFull.decoder_tape
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T02:13:50.464017+00:00
-- url     : https://prove2.me/theorems/45431025-06c5-55a0-9abb-238b6ee44f62
-- title:
--   Construction 5 — uniform tape decoding and root recovery in expected polynomial time
-- statement:
--   Let $F$ have $n$ elements, given by any polynomial-basis presentation. For $0\le t\le s\le n$, take any list enumerating an $s$-element set $r$ without repetition and any vector $a\in F^t$. Let $H$ be monic of degree $s$ with next $t$ coefficients $a$ in descending order and all remaining coefficients zero.
--
--   There exist a fixed fair-coin three-tape binary program and uniform constants $C>0$, $d\in\mathbb N$ such that, for all these inputs including arbitrary mismatched sketches,
--
--   $$
--   \mathbb E[T]\le C(1+s+t+\lceil\log_2 n\rceil)^d .
--   $$
--
--   Every halting run outputs the encoding of a duplicate-free enumeration of the following set. Seek a polynomial $L$ of degree less than $s-t$ agreeing with $H$ at at least $s-t/2$ points of $r$. If it exists and $H-L$ has exactly $s$ distinct roots in $F$, return that root set. In all other cases return $r$.
--
--   This is the operational recovery part of Theorem 6.1. It separates decoding, root extraction and runtime from the semantic and information-theoretic guarantees. The time is the extended tail-sum expectation over the local instruction trace.
-- source:
--   Dodis, Ostrovsky, Reyzin, Smith, https://arxiv.org/pdf/cs/0602007, Construction 5 (printed p. 21), Theorem 6.1 (p. 22), computational clause as specified by https://prove2.me/theorems/030c1ab8-bcd1-41dd-8ed9-53513f28f5bc

import Mathlib
import Definitions.hex_20.hex_7e.Def_FuzzyExtractors_ImprovedJSFull_Refinement
open FuzzyExtractors.ImprovedJSFull FuzzyExtractors.ImprovedJS

theorem FuzzyExtractors.ImprovedJSFull.decoder_tape :
    ∃ (A : Program) (C : ℝ) (d : ℕ), 0 < C ∧
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (P : Presentation F)
        (s t : ℕ), t ≤ s → s ≤ Fintype.card F →
        ∀ (r : SDifS F s) (xs : List F), Represents xs r → ∀ a : Fin t → F,
          expectedSteps A (P.recoveryInput s t xs a) ≤ timeBound C d s t P.universeBits ∧
          ∀ c j, firstHalt A (P.recoveryInput s t xs a) c j →
            ∃ (z : SDifS F s) (ys : List F), Represents ys z ∧
              readOutput (run A (P.recoveryInput s t xs a) c j) j = P.encodeList ys ∧
              DecoderRoots s t a r z := by sorry
