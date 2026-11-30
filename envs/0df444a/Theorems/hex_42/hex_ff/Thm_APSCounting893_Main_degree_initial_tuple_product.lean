-- Prove2me | Theorems.hex_42.hex_ff.Thm_APSCounting893_Main_degree_initial_tuple_product
-- name    : APSCounting893.Main.degree_initial_tuple_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:21:21.315513+00:00
-- url     : https://prove2.me/theorems/42ff658f-7a3c-4eed-bb0b-46c01f3a1d3d
-- title:
--   Mixed-radix reindexing of the actual initial-root product
-- statement:
--   For degrees $d_i\ge0$, put $e_i=\sum_{k<i}d_k$ and $A_i=\{e_i+1,\ldots,e_i+d_i\}\subset\mathbb Q$. There is a bijection from the integers $0\le t<\prod_{i<n}d_i$ to the actual selected-root tuples $\prod_{i<n}A_i$. If $a_i(t)$ is the actual mixed-radix digit of $t$, its coordinates satisfy
--   $$E(t)_i=e_i+a_i(t)+1.$$
--   For every commutative monoid and every function $f$ on the selected-root tuples,
--   $$\prod_{c\in\prod_{i<n}A_i} f(c)=\prod_{0\le t<\prod_{i<n}d_i}f(E(t)).$$
--
--   This identifies the algebraic initial-root product with the finite integer enumeration used by the uniform circuit construction, including empty degree blocks and the zero-dimensional product.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, the offsets before Lemma 5.2, printed p. 33 (PDF p. 35), the selected-root indexing in Lemmas 5.2–5.4, and the product indexed by these tuples in Definition 5.5 and Lemma 5.6, printed p. 35 (PDF p. 37). https://arxiv.org/pdf/2602.17904. This connects the explicit binary decoder to the actual resultant product in the coefficient algorithm used for STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_51.hex_b4.Def_APSCounting893_Main_DegreeInitialSets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.degree_initial_tuple_product (d : ℕ → ℕ) (n : ℕ) :
    ∃ E : Fin (∏ i : Fin n,d i.val) ≃ ((i : Fin n) → degreeInitialSet d i.val),
      (∀ (t : Fin (∏ i : Fin n,d i.val)) (i : Fin n),
        ((E t i : degreeInitialSet d i.val) : ℚ)=
          ((degreeOffset d i.val+
            ((finPiFinEquiv (n:=fun k : Fin n=>d k.val)).symm t i).val+1 : ℕ) : ℚ)) ∧
      ∀ {R : Type} [CommMonoid R] (f : ((i : Fin n) → degreeInitialSet d i.val) → R),
        (∏ c : ((i : Fin n) → degreeInitialSet d i.val),f c)=
          ∏ t : Fin (∏ i : Fin n,d i.val),f (E t) := by sorry
