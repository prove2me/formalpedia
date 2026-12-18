-- Prove2me | Theorems.hex_06.hex_d5.Thm_PlaceboDiscontinuity_lemma_C_2
-- name    : PlaceboDiscontinuity.lemma_C_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:00.229004+00:00
-- url     : https://prove2.me/theorems/06d509a4-0f6b-5145-b749-456f24aa1d15
-- title:
--   Lemma C.2 — homogeneous-effects identification of τ₀ (corrected: continuity at the cutoff)
-- statement:
--   Lemma C.2 (pp. 45-46). Under Assumptions C.1, C.2, C.3 and 4 (continuity on $\mathcal D(\epsilon)\cup\{d^*\}$), the $U$-conditional outcome jumps exist for every $u$, and $\tau_0=E[\lim_{\epsilon\downarrow0}(E[Y\mid d^*+\epsilon,U]-E[Y\mid d^*-\epsilon,U])\mid D=d^*]\,/\,E[\lim_{\epsilon\downarrow0}(E[A\mid d^*+\epsilon,U]-E[A\mid d^*-\epsilon,U])\mid D=d^*]$ whenever the denominator is nonzero.
--
--   Differences from the source:
--   - encoding: conditioning on D = d (and on U = u, Z = z) through densities, at single points including d* → a pointwise family of Markov kernels (law of U given D = d; of Z given D, U; of U given D, Z; of the noise given D, Z, U) defined for every d, with coherent disintegrations, P(u | d, z) ≪ P(u | d), measurable structural maps, and observed variables equal to the structural maps (so Assumption 2a holds by construction); reason: Mathlib's conditional expectation is only a.e.-defined and says nothing at d*; these are the paper's density-based conditional laws (Assumption 2c, p. 9)
--   - reading: independences X ⫫ V | D, U "for all d ∈ D(ε), z ∈ Z(ε)" and P(Z ∈ Z(ε) | D ∈ D(ε)) = 1 → equalities of the pointwise conditional laws for every d ∈ D(ε), z ∈ Z(ε) and every u; Z(ε) carries the law of Z given D = d, U = u for every d ∈ D(ε) and u; reason: the paper quantifies the independences pointwise over d and z; for conditional laws at points, conditional independence is equality of these laws
--   - reading: Assumption 2c (overlap): f(u) > 0 ⇒ f(a, d, z | u) > 0 → for d ∈ D(ε) the laws of U given D = d and given D = d* are mutually absolutely continuous; the treatment coordinate a is not imposed; reason: positivity of the densities near d*, including d* (p. 9), is what the proofs use to move almost-sure statements between D = d and D = d*; f(a, d, z | u) > 0 for both values of a contradicts the sharp design, where A is a function of D
--   - reading: exclusion (Assumption 2d) "almost surely" → for every d ∈ D(ε), z ∈ Z(ε) and u, almost surely in the noise given D = d, Z = z, U = u; reason: the pointwise conditional-law reading of "almost surely"
--   - correction: Assumption 4: d ↦ E[Y(a, D, U, η_y) | D = d, U = u] continuous for d ∈ D(ε), which excludes d* → continuous on D(ε) ∪ {d*}, with the potential outcomes integrable there and Y(1) − Y(0) integrable given D = d*; reason: the proof of Lemma 2 (p. 36) takes the limits at d*; Remark 1 and Figure 2 say "continuous at the cutoff". Literally the statement fails: Y(1, d*, U, η_y) = 1 and Y(a, d, U, η_y) = 0 otherwise satisfies Assumption 4 with τ₀ = 1 while every observable jump is 0
--   - reading: Assumption C.1: limits of E[A | D = d* ∓ ε, U]; Assumption C.3: Y(1, d, U, η_y) − Y(0, d, U, η_y) = τ₀ a.s. → for every u; for every d ∈ D(ε) and u, almost surely given D = d, U = u; reason: pointwise conditional-law reading
--   - encoding: lim_{ε↓0} … used as values → the limits are asserted to exist (Tendsto) and named; the U-wise jumps use limUnder with existence stated in the conclusion; reason: Lean convention; no instance changes
-- source:
--   arXiv:2507.12693v2, Lemma C.2, p. 45

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PlaceboDiscontinuity

/-- Lemma C.2 (limit under homogeneous effects, pp. 45-46). Under Assumptions C.1, C.2, C.3 and 4
(continuity read at the cutoff), for every `u` the `U`-conditional outcome jump exists, and
`τ₀ = E[lim_{ε↓0}(E[Y | d* + ε, U] − E[Y | d* − ε, U]) | D = d*] /
E[lim_{ε↓0}(E[A | d* + ε, U] − E[A | d* − ε, U]) | D = d*]` whenever the denominator is nonzero. -/
theorem lemma_C_2 {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (hC1 : M.AssumptionC1) (hC2 : M.AssumptionC2 ε Zε)
    (hC3 : M.AssumptionC3 ε) (h4 : M.Assumption4 ε) :
    (∀ u, ∃ L, Tendsto (fun e => M.EY_DU (M.dstar + e) u - M.EY_DU (M.dstar - e) u)
      (𝓝[>] 0) (𝓝 L)) ∧
    ((∫ u, M.jumpA_U u ∂(M.lawU M.dstar)) ≠ 0 →
      M.tau0 = (∫ u, M.jumpY_U u ∂(M.lawU M.dstar)) / ∫ u, M.jumpA_U u ∂(M.lawU M.dstar)) := by sorry

end PlaceboDiscontinuity
