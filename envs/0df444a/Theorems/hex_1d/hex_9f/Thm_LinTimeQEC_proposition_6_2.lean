-- Prove2me | Theorems.hex_1d.hex_9f.Thm_LinTimeQEC_proposition_6_2
-- name    : LinTimeQEC.proposition_6_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:38.119339+00:00
-- url     : https://prove2.me/theorems/1d9f9e57-3b97-57df-bf85-81a173821ddc
-- title:
--   Proposition 6.2 (p. 35): the β-duplication of a structured bipartite graph is structured
-- statement:
--   Let $\beta\in\mathbb N$ and let $G=(V,M)$ be a $(k,D)$-biregular structured bipartite graph. Then the β-duplication of $G$ is a $(k,\beta D)$-biregular structured bipartite graph.
--
--   Differences from the source:
--   - reading: "is a structured bipartite graph" → is a (k, βD)-biregular structured bipartite graph (Definition 6.2); reason: the duplicate has V′-degree k and M-degree βD; the proof builds Nbr′_u on [βD] ≅ [β] × [D] and special sets Q_i × [β] with the same s
--   - generalization: β ∈ ℕ (if ℕ starts at 1) → every β : ℕ, including β = 0; reason: at β = 0 the duplicate has no V-vertices and is trivially structured; specializes to β ≥ 1
-- source:
--   arXiv:2603.04543v2, Proposition 6.2, p. 35

import Mathlib
import Definitions.hex_30.hex_97.Def_LinTimeQEC_Structured

set_option autoImplicit false

namespace LinTimeQEC

/-- **Proposition 6.2** (arXiv:2603.04543v2, p. 35). Let `β ∈ ℕ` and let `G = (V, M)` be a
`(k, D)`-biregular structured bipartite graph. Then the β-duplication of `G` is a structured
bipartite graph (it is `(k, βD)`-biregular). -/
theorem proposition_6_2 {V M : Type} [Fintype V] [Fintype M] [DecidableEq V] [DecidableEq M]
    (β : ℕ) (adj : V → M → Bool) (k D : ℕ) (hG : IsStructured adj k D) :
    IsStructured (duplicate β adj) k (β * D) := by sorry

end LinTimeQEC
