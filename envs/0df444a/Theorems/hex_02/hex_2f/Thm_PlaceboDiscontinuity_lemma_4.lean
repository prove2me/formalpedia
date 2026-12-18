-- Prove2me | Theorems.hex_02.hex_2f.Thm_PlaceboDiscontinuity_lemma_4
-- name    : PlaceboDiscontinuity.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:50.773842+00:00
-- url     : https://prove2.me/theorems/022f647d-e291-5e95-a6d4-158ba4b4d94a
-- title:
--   Lemma 4 — under completeness, observed-data bridge solutions are structural bridges
-- statement:
--   Lemma 4 (p. 18). If Lemma 1(a),(b) and Assumption 6 hold and $E[Y\mid D=d,Z=z]$ exists, then any bounded measurable $h_+$ with $E[Y\mid D=d,Z=z]=\int h_+(d-d^*,w)\,dP(w\mid D=d,Z=z)$ for all $d\in\mathcal D_+(\epsilon)$, $z\in\mathcal Z(\epsilon)$ satisfies the bridge equation of Assumption 5, $E[Y\mid D=d,U]=\int h_+(d-d^*,w)\,dP(w\mid D=d,U)$ a.s., for all $d\in\mathcal D_+(\epsilon)$; likewise for $h_-$ on $\mathcal D_-(\epsilon)$.
--
--   Differences from the source:
--   - encoding: conditioning on D = d (and on U = u, Z = z) through densities, at single points including d* → a pointwise family of Markov kernels (law of U given D = d; of Z given D, U; of U given D, Z; of the noise given D, Z, U) defined for every d, with coherent disintegrations, P(u | d, z) ≪ P(u | d), measurable structural maps, and observed variables equal to the structural maps (so Assumption 2a holds by construction); reason: Mathlib's conditional expectation is only a.e.-defined and says nothing at d*; these are the paper's density-based conditional laws (Assumption 2c, p. 9)
--   - reading: independences X ⫫ V | D, U "for all d ∈ D(ε), z ∈ Z(ε)" and P(Z ∈ Z(ε) | D ∈ D(ε)) = 1 → equalities of the pointwise conditional laws for every d ∈ D(ε), z ∈ Z(ε) and every u; Z(ε) carries the law of Z given D = d, U = u for every d ∈ D(ε) and u; reason: the paper quantifies the independences pointwise over d and z; for conditional laws at points, conditional independence is equality of these laws
--   - reading: Assumption 6: for all d ∈ D(ε), z ∈ Z(ε), E{f(U) | D = d, Z = z} = 0 iff f(U) = 0 a.s. → for every d ∈ D(ε) and measurable f: if E[f(U) | D = d, Z = z] = 0 for every z ∈ Z(ε) then f(U) = 0 a.s. given D = d; reason: per single z the condition is unsatisfiable for non-degenerate U; completeness quantifies over z inside (Newey–Powell, p. 18); the converse direction is automatic
--   - encoding: E[Y | D = d, Z = z] → Y integrable given D = d, Z = z for d ∈ D(ε), z ∈ Z(ε); reason: the expectation is presupposed; this only excludes undefined cases
--   - reading: "a function h₊" solving the observed-data equation → h₊ measurable and bounded on (0, ε) (the class of Assumption 5); reason: Assumption 5 asks for a bounded solution; an unbounded observed-data solution would not produce one
--   - generalization: "then Assumption 5 holds" (a bounded solution exists) → h₊ itself solves the bridge equation of Assumption 5; reason: this is what the proof shows and it implies the existence statement
-- source:
--   arXiv:2507.12693v2, Lemma 4, p. 18

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PlaceboDiscontinuity

/-- Lemma 4 (factuals II, p. 18). Lemma 1 and Assumption 6 imply that a (bounded, measurable)
`h₊` solving the observed-data equation `E[Y | D = d, Z = z] = ∫ h₊(d − d*, w) dP(w | D = d, Z = z)`
for all `d ∈ D₊(ε)`, `z ∈ Z(ε)` solves the structural bridge equation of Assumption 5; likewise
for `h₋` on `D₋(ε)`. -/
theorem lemma_4 {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (h1a : M.YIndepZ ε Zε)
    (h1b : M.WIndepDZ ε Zε) (h6 : M.Assumption6 ε Zε) (hint : M.ObsIntegrable ε Zε) :
    (∀ hp : ℝ → 𝒲 → ℝ, M.IsObsBridgePlus ε Zε hp → M.IsBridgePlus ε hp) ∧
    (∀ hm : ℝ → 𝒲 → ℝ, M.IsObsBridgeMinus ε Zε hm → M.IsBridgeMinus ε hm) := by sorry

end PlaceboDiscontinuity
