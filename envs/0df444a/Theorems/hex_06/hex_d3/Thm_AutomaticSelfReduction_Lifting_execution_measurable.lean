-- Prove2me | Theorems.hex_06.hex_d3.Thm_AutomaticSelfReduction_Lifting_execution_measurable
-- name    : AutomaticSelfReduction.Lifting.execution_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:49:59.084178+00:00
-- url     : https://prove2.me/theorems/06d3060b-00de-4f67-a098-210088ae8d28
-- title:
--   Measurability of the execution of a LOCAL algorithm
-- statement:
--   Let $G$ be a $(\Delta,\delta)$-biregular 2-coloured graph and let $(S,\mu)$ be a shared-randomness space. For every $t$, the map sending the randomness of an execution (shared sample, port orders and random bit strings of all nodes) to the full-information states of all nodes after $t$ rounds is measurable. Consequently, for every $T$-round algorithm $A$, every edge $e$ and every label $\ell$, the event that $A$ outputs $\ell$ on $e$ is measurable.
--
--   This is the measurability needed to manipulate expectations of errors node by node.
-- source:
--   Balliu, d'Amore, Olivetti, Distributed Lower Bounds via Automatic Self-Reduction, STOC 2027 submission #338, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/338.pdf, §4 'Computable vs non-computable algorithms' (printed p. 12): algorithms are measurable maps

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local

open MeasureTheory

namespace AutomaticSelfReduction.Lifting

theorem execution_measurable {S : Type} [MeasurableSpace S] {L : Type} {n Δ δ T : ℕ}
    (G : Instance n Δ δ) :
    (∀ t : ℕ, Measurable (fun ω : Rand S G => states G ω t)) ∧
    ∀ (A : Algorithm S L Δ δ T) (e : Fin G.nW × Fin Δ) (ℓ : L),
      MeasurableSet {ω : Rand S G | output A G ω e = ℓ} := by sorry

end AutomaticSelfReduction.Lifting
