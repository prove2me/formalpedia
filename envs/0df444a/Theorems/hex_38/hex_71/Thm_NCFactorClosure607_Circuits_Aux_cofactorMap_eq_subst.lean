-- Prove2me | Theorems.hex_38.hex_71.Thm_NCFactorClosure607_Circuits_Aux_cofactorMap_eq_subst
-- name    : NCFactorClosure607.Circuits.Aux.cofactorMap_eq_subst
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:56:57.076293+00:00
-- url     : https://prove2.me/theorems/387101ae-9e68-42e6-8e34-9bcc433cd82d
-- title:
--   Identity (8): $T(P)=c^{-1}[P(M)]_{*,b}$
-- statement:
--   Identity (8) of Lemma 4.1. Let $(v,c,(d_\ell))$ be cofactor data with $b=|v|\ge 1$, let $T$ be the cofactor-removal map defined by the accepting runs of the weighted automaton of §3.1 (states $*,0,\dots,b$; copying loops at $*$, an $\varepsilon$-transition $*\to0$, advances $i\to i+1$ reading $v_{i+1}$ with label $1$, resets $i\to 0$ reading $v_{i+1}$ with label $-d_{i+1}c^{-1}$), and let $M_x$ be the transition matrices (7). Then for every $P\in F\langle X\rangle$
--   $$T(P) = c^{-1}\,\big[P\big((M_x)_{x\in X}\big)\big]_{*,b}.$$
--
--   This identity turns the run-sum definition of $T$ into a matrix substitution, which is what a circuit can implement.
--
--   **Formalization Note** The hypothesis $c\neq 0$ is not needed for the identity, since $c^{-1}$ appears on both sides.
-- source:
--   V. Arvind, P. S. Joglekar, Factor Closure in Noncommutative Algebraic Complexity, STOC 2027 submission #607, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/607.pdf, Lemma 4.1 eq. (8) and eq. (9), p.9

import Mathlib
import Definitions.hex_4f.hex_a9.Def_NCFactorClosure607_Circuits_TransitionMatrices

namespace NCFactorClosure607.Circuits.Aux

theorem cofactorMap_eq_subst {F : Type*} [Field F] {X : Type*} (data : CofactorData F X)
    (hb : 1 ≤ data.b) (P : FreeAlgebra F X) :
    data.cofactorMap P =
      algebraMap F (FreeAlgebra F X) data.c⁻¹ *
        data.substMatrix P none (some (Fin.last data.b)) := by sorry

end NCFactorClosure607.Circuits.Aux
