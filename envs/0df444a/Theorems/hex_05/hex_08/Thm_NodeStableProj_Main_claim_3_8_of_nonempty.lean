-- Prove2me | Theorems.hex_05.hex_08.Thm_NodeStableProj_Main_claim_3_8_of_nonempty
-- name    : NodeStableProj.Main.claim_3_8_of_nonempty
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-03T12:44:13.142216+00:00
-- url     : https://prove2.me/theorems/050893f5-a148-5eba-83b6-aa7554013aeb
-- title:
--   Claim 3.8 (corrected, with another vertex) — P^b_ω is a concurrent D̂-sparse composition of the SVT detectors
-- statement:
--   Let $0<D<\hat D$ be integers and $\tilde\varepsilon>0$, and let $G, G'$ be fixed-vertex node-neighbouring graphs with differing node $v^*$, where $v^*$ is isolated in $G$ and $V(G)$ has a vertex other than $v^*$. Let $\omega\in\mathrm{Good}_{v^*}$ with $k=(\hat D-D)/2$. Then there is an adversary $A$ whose mechanisms are indexed by $V(G)\setminus\{v^*\}$, with each mechanism the SVT detector with threshold $(D+\hat D)/2$ and parameter $\tilde\varepsilon$, such that $A$ and the identifier define a concurrent $\hat D$-sparse composition, the output law with bit $0$ is the law $P^0_\omega$ of $\tilde P(G)_{-v^*}$ with the randomness of the detector of $v^*$ fixed to $\omega$, and the output law with bit $1$ is $P^1_\omega$, the same for $G'$.
--
--   **Formalization Note.** The published form of this claim omits the hypothesis that $V(G)\setminus\{v^*\}$ is nonempty. Without it the statement is false: an adversary must name a mechanism in each query, so on the one-vertex graph, where there are no mechanisms, no adversary exists. The paper composes the $n-1$ other detectors, so it intends $n\ge 2$.
-- source:
--   Claim 3.8 of "Node Differential Privacy via Node-Stable Graph Projections" (STOC 2027 submission 1257), pp. 16-17, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1257.pdf, with the added hypothesis that V(G) minus v* is nonempty

import Mathlib
import Definitions.hex_3d.hex_db.Def_NodeStableProj_Main_Projection
import Definitions.hex_d4.hex_54.Def_NodeStableProj_Main_Concurrent

open MeasureTheory

namespace NodeStableProj.Main

theorem claim_3_8_of_nonempty (D Dhat : ℕ) (εt : ℝ) (hD : 0 < D) (hDD : D < Dhat) (hεt : 0 < εt)
    (G G' : Graph) (vstar : ℕ) (hGG' : FixedVertexNeighbors G G' vstar)
    (hiso : G.deg vstar = 0) (ω : ℕ → ℝ)
    (hω : Good (((Dhat : ℝ) - D) / 2) G.V.card ω)
    (hne : (G.V.erase vstar).Nonempty) :
    ∃ A : Adversary ↥(G.V.erase vstar) unitInterval Bool Graph,
      IsSparseComposition (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt) A Dhat ∧
      compositionLaw (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt) A false =
        projTildeLawFixing D Dhat εt G vstar ω ∧
      compositionLaw (fun _ => svtMechanism (((D : ℝ) + Dhat) / 2) εt) A true =
        projTildeLawFixing D Dhat εt G' vstar ω := by sorry

end NodeStableProj.Main
