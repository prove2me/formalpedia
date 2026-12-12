-- Prove2me | Theorems.hex_09.hex_56.Thm_PvsNP_WitnessGeneration_missing_answer_of_bounded_rank
-- name    : PvsNP.WitnessGeneration.missing_answer_of_bounded_rank
-- status  : Open
-- author  : @Jie Luo
-- created : 2026-12-12T07:51:01.617019+00:00
-- url     : https://prove2.me/theorems/09561661-4235-5ff3-aa1b-d62ddc9a70aa
-- title:
--   An early valid answer missed by a bounded universal enumeration
-- statement:
--   Is there one constant $R$ such that, at arbitrarily high polynomial cutoffs, the following finite experiment misses at least one of the first $RT$ valid words?
--
--   For a binary string $u$, let $[u]$ encode each bit $b$ by $1b$ and append a terminal zero. Take $x$ a binary string and $B,T$ natural numbers. Write $w=[x]1^B$ and $n=|w|+2$.
--
--   **Valid words.** Decode the first frame of $x$ as a verifier. A binary word $y$ is valid if $|y|\le B$ and the verifier halts on $[x]y$ within $B$ steps with output the single symbol one. Call this set $A$. Order it by increasing
--   $$
--   K(y)=2^{|y|}+\sum_{j=0}^{|y|-1} y_j 2^j,
--   $$
--   where $y_0$ is the first bit. The position $r_A(y)=|\{z\in A:K(z)\le K(y)\}|$ starts at one and counts only valid words.
--
--   **Trials.** Write $b(i)$ for the low-to-high binary digits of $i$ with the last digit removed, using the empty word at zero. For every pair $0\le i,j<T$, run the machine decoded from $b(i)$ on $[w]b(j)$ for $T$ ticks. Retain the outputs of halted trials, translating the symbol one to a one bit and every other symbol to a zero bit. Let $O_T$ be their set.
--
--   The claim is that there exists $R\in\mathbb N$ such that for every $k\in\mathbb N$ some $x,B,T$ satisfy
--   $$
--   n^k<T,\qquad \exists y\in A\setminus O_T,\quad r_A(y)\le RT.
--   $$
--   Other valid words can be covered in any number, even after this missing word in the order. Each cutoff bounds the two indices and each individual simulation.
-- source:
--   Original finite rank criterion for the Prove2Me frontier https://prove2.me/theorems/252d134f-3990-55cf-b7f3-b2d9be149610 . Its equivalence with that frontier is proved in the accompanying reduction PvsNP.GapHash.early_iff. General background on isolation and distinguishing descriptions is in M. Zimand, On the optimal compression of sets in PSPACE, https://arxiv.org/abs/1104.2816 , Section 1. This precise statement and the conditional two-tier random-access decoder are separate from that reference.

import Mathlib
import Definitions.hex_8d.hex_17.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Universal_Decode

open Turing.MultiTapeTM Turing.MultiTapeTM.Universal
set_option autoImplicit false

theorem PvsNP.WitnessGeneration.missing_answer_of_bounded_rank :
    ∃ R : ℕ, ∀ k : ℕ, ∃ (x : List Bool) (B T : ℕ),
      let w := frame x ++ List.replicate B true
      let run := fun p : ℕ × ℕ => simulate (decodeDesc p.1.bits.dropLast)
        ((frame w ++ p.2.bits.dropLast).map Bool.toNat) T
      let outputs := (((Finset.range T ×ˢ Finset.range T).filter
        (fun p => (run p).2 = true)).image
          (fun p => (run p).1.map (fun a => decide (a = 1))))
      let answers := ((Finset.range (2^(B+1))).image (fun i => i.bits.dropLast)).filter
        (fun y => y.length ≤ B ∧ simulate (decodeDesc (unframe x))
          ((frame x ++ y).map Bool.toNat) B = ([1],true))
      let key := fun z : List Bool => z.foldr (fun b m => b.toNat + 2*m) (1:ℕ)
      (w.length+2)^k < T ∧ ∃ y ∈ answers, y ∉ outputs ∧
        (answers.filter (fun z => key z ≤ key y)).card ≤ R*T := by sorry
