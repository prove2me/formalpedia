-- Prove2me | Theorems.hex_44.hex_48.Thm_ChainMapHierarchy_lemma_III_12
-- name    : ChainMapHierarchy.lemma_III_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:28:50.288516+00:00
-- url     : https://prove2.me/theorems/44483dcf-d57b-5830-995a-c3284a50c991
-- title:
--   Lemma III.12 — null-homotopic chain maps of sparse complexes have a local basis
-- statement:
--   Let $C,D$ be based chain complexes over $\mathbb F_2$ whose boundary matrices have at most $w$ nonzero entries in every row and column. Then the space of null-homotopic chain maps $\theta:C^\bullet\to D_\bullet$, i.e. the $0$-boundaries $\partial Q+Qd$ of $[C^\bullet,D_\bullet]$, has a basis whose elements each have at most $2w$ nonzero matrix entries in total, over all components.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - reading: "local: O(1) nonzero entries in total in each component $\theta_j$ (Definition III.10)" (O(1), understood along families, p. 10) → at most $2w$ nonzero entries in total over all components; reason: the elementary maps $Q^{c,d}_j$ of the proof give exactly this bound; a total bound implies the per-component bound and the family statement
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Lemma III.12, p. 16

import Mathlib
import Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Lemma III.12** (Local basis for null-homotopic chain maps), arXiv:2609.02999v1, p. 16.

Let `C`, `D` be based chain complexes over `𝔽₂` whose boundary matrices have at most `w` nonzero
entries in every row and column (sparse). Then the space of null-homotopic chain maps
`θ : C^• → D_•` (the `0`-boundaries `∂Q + Qd` of `[C^•, D_•]`) has a basis of local null-homotopic
chain maps: each basis element has at most `2w` nonzero matrix entries in total. -/
theorem lemma_III_12 (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex) (w : ℕ)
    (hCw : C.IsSparse w) (hDw : D.IsSparse w) :
    ∃ B : Set ((chainMapComplex C D).ι → ZMod 2),
      LinearIndependent (ZMod 2) (fun θ : B => (θ : (chainMapComplex C D).ι → ZMod 2)) ∧
      Submodule.span (ZMod 2) B = (chainMapComplex C D).boundaries 0 ∧
      ∀ θ ∈ B, (Finset.univ.filter fun p => θ p ≠ 0).card ≤ 2 * w := by sorry

end ChainMapHierarchy
