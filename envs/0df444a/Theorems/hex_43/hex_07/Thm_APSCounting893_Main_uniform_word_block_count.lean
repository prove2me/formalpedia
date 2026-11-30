-- Prove2me | Theorems.hex_43.hex_07.Thm_APSCounting893_Main_uniform_word_block_count
-- name    : APSCounting893.Main.uniform_word_block_count
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:42:12.837178+00:00
-- url     : https://prove2.me/theorems/43072c4d-6fad-5ecd-b0f9-a60c45ea0a1a
-- title:
--   Independent uniform grid samples from disjoint random bit blocks
-- statement:
--   For any number $s$ of samples and block width $k$, let $\mathrm{Good}$ be any predicate on $s$ natural numbers. Splitting an $sk$-bit word into $s$ disjoint consecutive $k$-bit blocks and reading each block in binary gives the exact counting identity
--   $$
--   \#\{w\in\{0,1\}^{sk}:\mathrm{Good}(\operatorname{blocks}(w))\}
--   =
--   \#\{\theta\in\{0,\ldots,2^k-1\}^{s}:\mathrm{Good}(\theta)\}.
--   $$
--   Consequently independent uniform grid coordinates of size $2^k$ can be sampled by exactly $sk$ unbiased random bits, with no rejection or distributional approximation. Adding one to each coordinate gives the grid $\{1,\ldots,2^k\}$ used in the source. Empty sample tuples and zero-width blocks are included.
-- source:
--   Agarwal, Hari, Pandey and Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 6.2 power-of-two sampling grid and proof of Theorem 1.3 polynomial random-bit implementation, printed pp. 25–27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.uniform_word_block_count (s k : ℕ)
    (Good : (Fin s → ℕ) → Prop) :
    Set.ncard {w : Word | w.length=s*k ∧
      Good (fun i => Turing.MultiTapeTM.ofBits ((w.drop (i.val*k)).take k))} =
      Set.ncard {theta : Fin s → Fin (2^k) | Good (fun i => (theta i).val)} := by sorry
