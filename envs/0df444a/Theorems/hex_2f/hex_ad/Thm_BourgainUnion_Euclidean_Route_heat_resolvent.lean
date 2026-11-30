-- Prove2me | Theorems.hex_2f.hex_ad.Thm_BourgainUnion_Euclidean_Route_heat_resolvent
-- name    : BourgainUnion.Euclidean.Route.heat_resolvent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:22:22.625955+00:00
-- url     : https://prove2.me/theorems/2fad8b4f-6b39-4821-8ea0-7c5ba3ee9255
-- title:
--   Resolvent of the reversible heat semigroup
-- statement:
--   Let $L$ be the (non-normalized) Laplacian of a loopless weighted graph with weights $w_{bc}\ge0$ on a finite set $B$, let $s_b>0$ be vertex weights, $C=\operatorname{diag}(s_b)$, and $P(t)=e^{-tC^{-1}L}$ for $t\ge0$. Then each entry $t\mapsto e^{-t}P(t)_{bc}$ is integrable on $(0,\infty)$, and
--   $$(L+C)\,R\,C^{-1}=\mathrm{Id},\qquad R=\int_0^\infty e^{-t}P(t)\,dt,$$
--   i.e. $(L+C)^{-1}=\int_0^\infty e^{-t}P(t)C^{-1}\,dt$.
--
--   This is the integral representation $M^{-1}=(\mathrm{Id}+K)^{-1}C^{-1}=\int_0^\infty e^{-t}P(t)C^{-1}\,dt$ with $M=L+C$, $K=C^{-1}L$, used in the proof of Lemma 4.6 to write the eliminated weights as averages of the heat kernels of Claim 4.5.
-- source:
--   Dimitar Chakarov, Sepideh Mahabadi, Yury Makarychev, Ali Vakilian, Bourgain's Theorem for a Union of Euclidean Metric Spaces, STOC 2027 submission #699 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/699.pdf, proof of Lemma 4.6, p. 17 (display after eq. (11))

import Mathlib
import Definitions.hex_45.hex_59.Def_BourgainUnion_Euclidean_EmbeddingModel
import Definitions.hex_ea.hex_bb.Def_BourgainUnion_Euclidean_GraphModel

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section

namespace BourgainUnion.Euclidean.Route

/-- The resolvent `(C + L)^{-1} = ∫_0^∞ e^{-t} P(t) C^{-1} dt` of the heat semigroup
`P(t) = exp(-t C^{-1} L)` (used in the proof of Lemma 4.6, p.17). -/
theorem heat_resolvent {B : Type*} [Fintype B] [DecidableEq B]
    (G : ClusterDecomp.WGraph B) (hG : Loopless G) (s : B → ℝ) (hs : ∀ b, 0 < s b) :
    (∀ b c, MeasureTheory.IntegrableOn
      (fun t => Real.exp (-t) * heatMatrix G.w s t b c) (Set.Ioi 0)) ∧
    (laplacian G.w + Matrix.diagonal s) *
      Matrix.of (fun b c => (∫ t in Set.Ioi (0:ℝ), Real.exp (-t) * heatMatrix G.w s t b c) / s c)
      = 1 := by sorry

end BourgainUnion.Euclidean.Route
