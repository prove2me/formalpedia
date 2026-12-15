-- Prove2me | Theorems.hex_0b.hex_31.Thm_Young_Hybrid_sum_pairs_eq_sum_sum_prime
-- name    : Young.Hybrid.sum_pairs_eq_sum_sum_prime
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:08.085791+00:00
-- url     : https://prove2.me/theorems/0b318e99-a071-546a-8243-41972a74b473
-- title:
--   Writing a sum over pairs as an iterated sum
-- statement:
--   If every $(a,b)\in P$ has $1\le a\le B$ and $1\le b\le L(a)$, then $$\sum_{p\in P}f(p)=\sum_{a=1}^{B}\sum_{b=1}^{L(a)}\mathbf 1_{(a,b)\in P}\,f(a,b).$$
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Trivial`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Trivial.lean#L105-L120

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

theorem Young.Hybrid.sum_pairs_eq_sum_sum_prime {β : Type*} [AddCommMonoid β] (P : Finset (ℕ × ℕ)) (B : ℕ)
    (L : ℕ → ℕ) (hP : ∀ p ∈ P, (1 ≤ p.2 ∧ p.2 ≤ L p.1) ∧ (1 ≤ p.1 ∧ p.1 ≤ B))
    (f : ℕ × ℕ → β) :
    ∑ p ∈ P, f p = ∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 (L a), if (a, b) ∈ P then f (a, b) else 0 := by sorry
