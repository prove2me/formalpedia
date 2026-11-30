-- Prove2me | Theorems.hex_0e.hex_97.Thm_MultiplierAssoc206_Resolution_Infra_spm_width_lower_bound
-- name    : MultiplierAssoc206.Resolution.Infra.spm_width_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:02:46.376764+00:00
-- url     : https://prove2.me/theorems/0e976790-4638-5521-9fbb-274360eac776
-- title:
--   Width lower bound $\Gamma r/(2\Delta)$ for the star-local extension $\mathsf{SPM}(H)$
-- statement:
--   Let $H=(U,V,E)$ be a bipartite graph with $|U|>|V|$ and maximum degree at most $\Delta$. Suppose that $H$ is an $(r,\Gamma)$-boundary expander with $\Gamma\ge1$ and $r\ge2$, i.e. $|\delta(S)|\ge\Gamma|S|$ for every $S\subseteq U$ with $|S|\le r$, where $\delta(S)$ is the set of vertices of $V$ with exactly one neighbour in $S$, and that $H$ has a matching covering $V$. Then every resolution refutation $\pi$ of the star-local extension $\mathsf{SPM}(H)$ (Definition 5.2) satisfies
--
--   $$\Gamma\, r\;\le\;2\Delta\cdot w(\pi).$$
--
--   This is the width lower bound of Itsykson, Slabodkin and Sokolov for the perfect-matching principle on boundary expanders (Theorem 1.1 / Lemma 3.2 of ISS15), adapted to the extension variables $Z_{w,f}$: the measure $\mu(C)=\min\{|S\cap U| : S\subseteq U\cup V,\ S \text{ properly implies } C\}$ is subadditive, a clause of measure in $(r/2,r]$ exists, and for each boundary vertex of the corresponding set the clause must mention an edge variable at that vertex or an extension variable at it or at one of its neighbours. Combined with the size–width tradeoff it yields Theorem 5.6.
--
--   **Formalization Note** Here a proper assignment satisfies every $\mathrm{Def}(Z_{w,f})$ and selects at most one edge at each vertex; $w(\pi)$ is `derivWidth π`.
-- source:
--   Itsykson–Slabodkin–Sokolov, Resolution complexity of perfect matching principles for sparse graphs, ECCC TR14-093, https://eccc.weizmann.ac.il/report/2014/093/, Theorem 1.1 and Lemma 3.2 (pp.3,5-6); used in Liew, Associativity of Multiplication Is Hard for Resolution (STOC 2027 #206), proof of Theorem 5.6, p.9

import Mathlib
import Definitions.hex_03.hex_50.Def_MultiplierAssoc206_Resolution_Graph

namespace MultiplierAssoc206.Resolution.Infra

open MultiplierAssoc206.Resolution

/-- Width lower bound for the star-local extension `SPM(H)` (Itsykson–Slabodkin–Sokolov,
Lemma 3.2, adapted to extension variables): if `H = (U, V, E)` with `|U| > |V|` has maximum
degree at most `Δ`, is an `(r, Γ)`-boundary expander with `Γ ≥ 1`, `r ≥ 2`, and has a matching
covering `V`, then every resolution refutation of `SPM(H)` has width at least `Γ r / (2Δ)`. -/
theorem spm_width_lower_bound {U V : Type} [Fintype U] [Fintype V]
    (hUV : Fintype.card V < Fintype.card U) (E : Finset (U × V)) (Δ : ℕ) (r Γ : ℝ)
    (hΓ : 1 ≤ Γ) (hr : 2 ≤ r) (hdeg : MaxDegLE E Δ) (hexp : IsBoundaryExpander E r Γ)
    (hmatch : HasMatchingCoveringV E) (π : List (Clause (ExtVar E)))
    (hπ : IsRefutation (SPM E) π) :
    Γ * r ≤ 2 * Δ * (derivWidth π : ℝ) := by sorry

end MultiplierAssoc206.Resolution.Infra
