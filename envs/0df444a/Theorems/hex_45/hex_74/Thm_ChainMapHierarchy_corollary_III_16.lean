-- Prove2me | Theorems.hex_45.hex_74.Thm_ChainMapHierarchy_corollary_III_16
-- name    : ChainMapHierarchy.corollary_III_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:29:08.916482+00:00
-- url     : https://prove2.me/theorems/45742ab2-e68b-5ae5-803b-565dd2ba3789
-- title:
--   Corollary III.16 — the chain map complex of sparse based complexes is a sparse based complex
-- statement:
--   For based chain complexes $C,D$ over $\mathbb F_2$, the chain map complex $[C^\bullet,D_\bullet]$, with its elementary-map basis, is a based chain complex. If the boundary matrices of $C$ and $D$ have at most $w$ nonzero entries in every row and column, then so do those of $[C^\bullet,D_\bullet]$ with $2w$ in place of $w$. Hence it is sparse and defines an auxiliary qLDPC CSS code by Theorem III.2.
--
--   Differences from the source:
--   - reading: "based": a finite basis $B(C_j)$ in each degree (Definition III.1) → one finite basis graded by $\mathbb Z$, so only finitely many $C_j$ are nonzero (Definition B.1); reason: Definition B.1 makes boundedness part of "based", and Appendix B (Eq. (B7)) notes that the $\oplus$ internal hom of Eq. (47) needs it; for unbounded inputs $[C,D]_j$ need not be finite-dimensional, so Corollary III.16 and Theorem III.20 would fail
--   - encoding: a based chain complex ($\partial_j\partial_{j+1}=0$, $\partial$ lowers the degree by one) → the data `BasedComplex` together with the hypothesis `IsChainComplex`; reason: the complex axioms are a separate predicate so that constructions (tensor products, internal homs) are plain data; the instances are the same
--   - reading: "sparse" (O(1), understood along families, p. 10) → row and column weights $\le2w$ when those of $C,D$ are $\le w$; reason: the two terms of Eq. (48) each contribute at most $w$ entries; the bound implies the family statement
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Corollary III.16, p. 19

import Mathlib
import Definitions.hex_2e.hex_9b.Def_ChainMapHierarchy_ChainMapComplex

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

open BasedComplex

/-- **Corollary III.16** (Chain map complex as a qLDPC CSS code), arXiv:2609.02999v1, p. 19.

For based chain complexes `C`, `D` over `𝔽₂`, the chain map complex `[C^•, D_•]` with its
elementary-map basis is a based chain complex, and if the boundary matrices of `C` and `D` have at
most `w` nonzero entries in every row and column, those of `[C^•, D_•]` have at most `2w`: it is
sparse and defines a qLDPC CSS code by Theorem III.2. -/
theorem corollary_III_16 (C D : F2Complex) (hC : C.IsChainComplex) (hD : D.IsChainComplex) :
    (chainMapComplex C D).IsChainComplex ∧
      ∀ w : ℕ, C.IsSparse w → D.IsSparse w → (chainMapComplex C D).IsSparse (2 * w) := by sorry

end ChainMapHierarchy
