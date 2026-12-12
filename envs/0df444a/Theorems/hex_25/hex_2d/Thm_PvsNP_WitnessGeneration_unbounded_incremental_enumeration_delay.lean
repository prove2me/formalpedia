-- Prove2me | Theorems.hex_25.hex_2d.Thm_PvsNP_WitnessGeneration_unbounded_incremental_enumeration_delay
-- name    : PvsNP.WitnessGeneration.unbounded_incremental_enumeration_delay
-- status  : Open
-- author  : @Jie Luo
-- created : 2026-12-12T06:21:09.974237+00:00
-- url     : https://prove2.me/theorems/252d134f-3990-55cf-b7f3-b2d9be149610
-- title:
--   Can universal witness enumeration stall beyond every polynomial in its input and progress?
-- statement:
--   Consider the following fixed finite enumeration procedure. For a bit string $u$ let $[u]$ replace each bit $b$ with $1b$ and then append a terminal zero. Take a bit string $x$ and natural numbers $B,T$. Write $w=[x]1^B$ and $n=|w|+2$.
--
--   **Answers.** Decode the first frame of $x$ as a native verifier. An answer $y$ must have length at most $B$ and the verifier must halt on $[x]y$ within $B$ steps, outputting just the symbol one. Let $A$ be the set of all such answers.
--
--   **Enumeration.** Write $b(i)$ for the least-significant-bit-first binary digits of $i$ with the final digit removed, using the empty word at zero. For every pair $0\le i,j<T$ decode $b(i)$ as a machine. Run it on $[w]b(j)$ for $T$ steps. If it has halted, convert each output symbol to one if equal to one and to zero otherwise. Let $S_T$ contain the distinct converted outputs that belong to $A$, and set $s=|S_T|$.
--
--   Is it true that for every natural number $k$ there is a finite choice of $x,B,T$ such that
--   $$
--    |x|+2\le s<|A|,\qquad (n+s)^k<T\,?
--   $$
--
--   In particular, the search must already have made positive progress. The question is whether it can still be incomplete after a cutoff exceeding the indicated power of the input size plus the progress so far. The cutoff is a per-trial step bound and an index bound, not the running time for performing all trials. The finite set $A$ in the formal statement is enumerated using the same digit convention, which covers all words of length at most $B$ via an extra terminal one.
-- source:
--   Original finite experiment for the Prove2Me mission P vs NP, developed from https://prove2.me/theorems/37bd4490-9c3f-5b5b-b726-20961720df3f . Exact Lean interface PvsNP.Many.Experiment, with both implications proved in experiment_iff. Related background on incremental enumeration and EnumP is in Yann Strozecki, Enumeration Complexity, Chapter 3, https://yann-strozecki.github.io/Manuscript.pdf . The specific two-index interpreter, positive-progress condition and cutoff inequality are our formulation, not attributed to that reference.

import Mathlib
import Definitions.hex_8d.hex_17.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Decode

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.WitnessGeneration.unbounded_incremental_enumeration_delay :
    ∀ k : ℕ, ∃ (x : List Bool) (B T : ℕ),
      let w := frame x ++ List.replicate B true
      let run := fun p : ℕ × ℕ => simulate (decodeDesc p.1.bits.dropLast)
        ((frame w ++ p.2.bits.dropLast).map Bool.toNat) T
      let outputs := (((Finset.range T ×ˢ Finset.range T).filter
        (fun p => (run p).2 = true)).image
          (fun p => (run p).1.map (fun a => decide (a = 1))))
      let answers := ((Finset.range (2^(B+1))).image (fun i => i.bits.dropLast)).filter
        (fun y => y.length ≤ B ∧ simulate (decodeDesc (unframe x))
          ((frame x ++ y).map Bool.toNat) B = ([1],true))
      let s := (answers ∩ outputs).card
      x.length+2 ≤ s ∧ s < answers.card ∧ (w.length+2+s)^k < T := by sorry
