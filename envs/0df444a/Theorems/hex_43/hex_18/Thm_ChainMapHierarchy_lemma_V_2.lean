-- Prove2me | Theorems.hex_43.hex_18.Thm_ChainMapHierarchy_lemma_V_2
-- name    : ChainMapHierarchy.lemma_V_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:45:23.632039+00:00
-- url     : https://prove2.me/theorems/43184baa-5895-598c-a63b-8cd13e3dcd48
-- title:
--   Lemma V.2 — the invariant $I_M(\{\gamma_{p_j}\})$ depends only on (co)homology classes
-- statement:
--   Let $C$ be a based binary complex with a cup product, $\ell=n+1$, let $\gamma_j$ be cocycles of degrees $p_j$ with $\sum_jp_j=\ell$, and let $M$ be an $\ell$-cycle. If each $\gamma'_j$ differs from $\gamma_j$ by a coboundary and $M'$ differs from $M$ by a boundary, then
--   $$I_{M'}(\{\gamma'_j\})=I_M(\{\gamma_j\}),\qquad I_M(\{\gamma_j\})=\int_M\gamma_1\smile(\gamma_2\smile(\cdots\smile\gamma_\ell)).$$
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - encoding: $\ell$ cocycles → $\ell=n+1\ge1$ cocycles; reason: the invariant needs at least one cochain
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Lemma V.2, p. 49

import Mathlib
import Definitions.hex_0c.hex_4f.Def_ChainMapHierarchy_CupProduct

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Lemma V.2** (Cohomology invariants), arXiv:2609.02999v1, p. 49.

Let `C` be a based binary (co)chain complex with a cup product, `ℓ = n + 1`, `γ_j` cocycles of
degrees `p_j` with `Σ p_j = ℓ`, and `M` an `ℓ`-cycle. Then the invariant
`I_M({γ_j}) = ∫_M γ_1 ⌣ (γ_2 ⌣ (⋯ ⌣ γ_ℓ))` (Eq. (239)) only depends on the cohomology classes of the
`γ_j` and the homology class of `M`. -/
theorem lemma_V_2 (C : F2Complex) (hC : C.IsChainComplex) (P : CupProduct C) (n : ℕ)
    (p : Fin (n + 1) → ℤ) (hp : ∑ j, p j = (n : ℤ) + 1)
    (γ γ' : Fin (n + 1) → C.ι → ZMod 2) (hγ : ∀ j, γ j ∈ C.cocycles (p j))
    (hγ' : ∀ j, γ' j - γ j ∈ C.coboundaries (p j))
    (M M' : C.ι → ZMod 2) (hM : M ∈ C.cycles ((n : ℤ) + 1))
    (hM' : M' - M ∈ C.boundaries ((n : ℤ) + 1)) :
    invariant P.toCochainProduct n γ' M' = invariant P.toCochainProduct n γ M := by sorry

end ChainMapHierarchy
