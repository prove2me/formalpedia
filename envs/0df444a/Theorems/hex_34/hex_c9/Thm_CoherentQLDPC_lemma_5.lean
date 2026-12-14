-- Prove2me | Theorems.hex_34.hex_c9.Thm_CoherentQLDPC_lemma_5
-- name    : CoherentQLDPC.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:21:58.333379+00:00
-- url     : https://prove2.me/theorems/34c98f9b-56ed-5b49-9630-40662842376a
-- title:
--   Lemma 5 — maps annihilating $\mathrm{id}-D_A$ are trace functionals
-- statement:
--   Let $A$ be a finite-dimensional system, $\tau_A=I_A/\dim A$ and $D_A(X)=\mathrm{Tr}(X)\tau_A$ the completely depolarizing channel. Let $L$ be a linear map on operators of $A$.
--
--   **Lemma 5.**
--
--   1. $L\circ(\mathrm{id}-D_A)=0$ if and only if
--   $$L(X)=\mathrm{Tr}(X)\,L(\tau_A)\qquad\text{for every operator }X\text{ on }A.$$
--   2. If $L\circ(\mathrm{id}-D_A)=0$, then for every finite-dimensional reference system $R$,
--   $$(L\otimes\mathrm{id}_R)\circ\big((\mathrm{id}-D_A)\otimes\mathrm{id}_R\big)=0.$$
--
--   The lemma identifies the error contributions that carry no logical information: they depend on the logical input only through its trace.
--
--   **Formalization Note** $L\otimes\mathrm{id}_R$ is the blockwise map of the published diamond-norm module, with the reference factor first.
--
--   Differences from the source:
--   - generalization: A is the logical system ℂ^{2^k} → A is any finite-dimensional system; reason: the proof uses nothing about A
--   - encoding: L ⊗ id_R for every finite-dimensional R → R ranges over finite index types and L ⊗ id_R acts blockwise; reason: same maps
-- source:
--   Han, Zhao, Xu, Wang, Liu, Coherent error threshold for quantum LDPC codes, arXiv:2609.20537v1, Lemma 5, eqs. (B11)–(B12), p. 9

import Mathlib
import Definitions.hex_b0.hex_ab.Def_CoherentQLDPC_Channels

open Matrix
open scoped ENNReal

namespace CoherentQLDPC

/-- **Lemma 5**, arXiv:2609.20537v1, p. 9. For a linear map `L` with input system `A`:
`L ∘ (id − D_A) = 0` iff `L(X) = Tr(X) L(τ_A)` for every operator `X` on `A` (B11); moreover, if
`L ∘ (id − D_A) = 0`, then for every finite-dimensional reference system `R`,
`(L ⊗ id_R) ∘ ((id − D_A) ⊗ id_R) = 0` (B12). -/
theorem lemma_5 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (L : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) :
    ((⇑L ∘ (id - depol a) = 0) ↔ ∀ X : Matrix a a ℂ, L X = X.trace • L (tau a)) ∧
      (⇑L ∘ (id - depol a) = 0 → ∀ (R : Type) [Fintype R] [DecidableEq R],
        RandomDimReduction.Channel.stabilize (r := R) ⇑L ∘
            RandomDimReduction.Channel.stabilize (r := R) (id - depol a) = 0) := by sorry

end CoherentQLDPC
