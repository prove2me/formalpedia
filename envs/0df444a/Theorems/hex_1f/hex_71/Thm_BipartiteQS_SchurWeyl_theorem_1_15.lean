-- Prove2me | Theorems.hex_1f.hex_71.Thm_BipartiteQS_SchurWeyl_theorem_1_15
-- name    : BipartiteQS.SchurWeyl.theorem_1_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:04:07.891797+00:00
-- url     : https://prove2.me/theorems/1f716b66-b099-5d45-88b7-707a2f07f079
-- title:
--   Theorem 1.15 — $f^\lambda=\#\mathrm{SYT}(\lambda)$, $t_\lambda(d)=\#\mathrm{SSYT}(\lambda,d)$ and $d^k=\sum_{\lambda\vdash(k,d)}t_\lambda(d)f^\lambda$
-- statement:
--   Let $f^\lambda=\dim V_\lambda$ be the dimension of the irreducible representation of $S_k$ associated with $e_T$ (Theorem 1.14). Let $t_\lambda(d)$ be the dimension of the corresponding representation $U_T=V(e_T)\mathcal H$ of $U(d)$ on $\mathcal H=(\mathbb C^d)^{\otimes k}$ (p. 10), i.e. the rank of $V(e_T)$. Then, for every $\lambda\vdash k$ and every standard tableau $T$ of frame $\lambda$:
--   $$f^\lambda=|\{T\mid T\text{ standard Young tableau with }F(T)=\lambda\}|\quad(1.15)$$
--   $$t_\lambda(d)=|\{T\mid T\text{ semistandard Young tableau with }F(T)=\lambda\text{ and numbers }\{1,\dots,d\}\}|\quad(1.16)$$
--   and
--   $$d^k=\sum_{\lambda\vdash(k,d)}t_\lambda(d)\,f^\lambda\quad(1.17),$$
--   where in (1.17) $t_\lambda(d)$ and $f^\lambda$ are given by the counts (1.16) and (1.15).
--
--   Differences from the source:
--   - reading: t_λ(d) = “the dimension of the corresponding irreducible representation of U(d)” → rank of V(e_T) on (ℂ^d)^{⊗k}, T a standard tableau of frame λ; reason: p. 10 identifies the representation of U(d) corresponding to V_λ with U_T = V(e_T)H; this avoids defining U_λ through Theorem 1.10
--   - reading: (1.17) in terms of t_λ(d), f^λ → (1.17) with the tableau counts of (1.15)–(1.16); reason: equivalent in the presence of (1.15) and (1.16), which are conjuncts of the same statement
--   - generalization: (1.16) for frames that label representations of U(d) (λ ⊢ (k, d)) → (1.16) for every λ ⊢ k; reason: for λ with more than d rows both sides are 0 (no semistandard tableau with numbers in {1, …, d}; V(e_T) = 0 by Corollary 1.23); it specializes to λ ⊢ (k, d)
--   - encoding: representations of G on finite-dimensional complex vector spaces → Representation ℂ G V on V : Type with [FiniteDimensional ℂ V]; reason: Lean convention (universe 0); every finite-dimensional complex representation is isomorphic to one on such a type
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 1.15, p. 14

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions
import Definitions.hex_61.hex_97.Def_BipartiteQS_SchurWeyl_Young

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

open Matrix
open scoped Kronecker

/-- **Theorem 1.15** (Christandl, arXiv:quant-ph/0604183v1, p. 14). Let `f^λ = dim V_λ` (the
irreducible representation of `S_k` associated with `e_T`, Theorem 1.14) and let `t_λ(d)` be the
dimension of the corresponding representation `U_T = V(e_T) H` of `U(d)` on
`H = (ℂ^d)^{⊗k}` (p. 10). Then
`f^λ = |{T | T standard Young tableau with F(T) = λ}|` (1.15),
`t_λ(d) = |{T | T semistandard Young tableau with F(T) = λ and numbers {1, …, d}}|` (1.16), and
`d^k = ∑_{λ ⊢ (k,d)} t_λ(d) f^λ` (1.17). -/
theorem theorem_1_15 (k d : ℕ) :
    -- (1.15)
    (∀ (fr : Frame k k) (T : StdTableau fr)
      (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (Equiv.Perm (Fin k)) V),
        ρ.IsIrreducible → AssociatedWith ρ (youngSym T.1) →
          Module.finrank ℂ V = Fintype.card (StdTableau fr)) ∧
    -- (1.16)
    (∀ (fr : Frame k k) (T : StdTableau fr),
      (permAlg d k (youngSym T.1)).rank = Fintype.card (SSYT fr d)) ∧
    -- (1.17)
    d ^ k = ∑ fr : Frame k d, Fintype.card (SSYT fr d) * Fintype.card (StdTableau fr) := by sorry

end BipartiteQS.SchurWeyl
