-- Prove2me | Theorems.hex_37.hex_20.Thm_PlaceboDiscontinuity_lemma_A_1
-- name    : PlaceboDiscontinuity.lemma_A_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:44.970857+00:00
-- url     : https://prove2.me/theorems/3720bc75-5988-5850-b2cf-1e382acd313d
-- title:
--   Lemma A.1 — mixture representations of P(y|d,z) and P(w|d,z) over P(u|d,z)
-- statement:
--   Lemma A.1 (p. 37). If the independences (a) and (b) of Lemma 1 hold, then for all $d\in\mathcal D(\epsilon)$, $z\in\mathcal Z(\epsilon)$: $P(y\mid d,z)=\int P(y\mid d,u)\,dP(u\mid d,z)$ and $P(w\mid d,z)=\int P(w\mid d,u)\,dP(u\mid d,z)=\int P(w\mid u)\,dP(u\mid d,z)$, where $P(w\mid u)$ is (any) common law of $W$ given $U=u$ from Lemma 1b.
--
--   Differences from the source:
--   - encoding: conditioning on D = d (and on U = u, Z = z) through densities, at single points including d* → a pointwise family of Markov kernels (law of U given D = d; of Z given D, U; of U given D, Z; of the noise given D, Z, U) defined for every d, with coherent disintegrations, P(u | d, z) ≪ P(u | d), measurable structural maps, and observed variables equal to the structural maps (so Assumption 2a holds by construction); reason: Mathlib's conditional expectation is only a.e.-defined and says nothing at d*; these are the paper's density-based conditional laws (Assumption 2c, p. 9)
--   - reading: independences X ⫫ V | D, U "for all d ∈ D(ε), z ∈ Z(ε)" and P(Z ∈ Z(ε) | D ∈ D(ε)) = 1 → equalities of the pointwise conditional laws for every d ∈ D(ε), z ∈ Z(ε) and every u; Z(ε) carries the law of Z given D = d, U = u for every d ∈ D(ε) and u; reason: the paper quantifies the independences pointwise over d and z; for conditional laws at points, conditional independence is equality of these laws
--   - reading: P(w | u) → any law ν(u) of W given U = u that is the law of W given D = d′, Z = z′, U = u for all d′ ∈ D(ε), z′ ∈ Z(ε) (Lemma 1b); reason: the paper's assumptions are local to the cutoff; this is the conditional law Lemma 1b provides
-- source:
--   arXiv:2507.12693v2, Lemma A.1, p. 37

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PlaceboDiscontinuity

/-- Lemma A.1 (towards factuals, p. 37). Lemma 1 implies, for all `d ∈ D(ε)` and `z ∈ Z(ε)`,
`P(y | d, z) = ∫ P(y | d, u) dP(u | d, z)` and
`P(w | d, z) = ∫ P(w | d, u) dP(u | d, z) = ∫ P(w | u) dP(u | d, z)`, where `P(w | u)` is the common
law of `W` given `U = u` of Lemma 1b. -/
theorem lemma_A_1 {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (h1a : M.YIndepZ ε Zε)
    (h1b : M.WIndepDZ ε Zε) :
    ∀ d ∈ Dnbhd M.dstar ε, ∀ z ∈ Zε,
      M.lawY_DZ d z = (M.uGivenDZ (d, z)).bind (M.lawY_DU d) ∧
      M.lawW_DZ d z = (M.uGivenDZ (d, z)).bind (M.lawW_DU d) ∧
      ∀ ν : 𝒰 → Measure 𝒲, (∀ d' ∈ Dnbhd M.dstar ε, ∀ z' ∈ Zε, ∀ u, M.lawW_DZU d' z' u = ν u) →
        M.lawW_DZ d z = (M.uGivenDZ (d, z)).bind ν := by sorry

end PlaceboDiscontinuity
