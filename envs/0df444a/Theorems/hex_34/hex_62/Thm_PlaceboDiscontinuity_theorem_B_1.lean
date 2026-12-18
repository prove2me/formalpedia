-- Prove2me | Theorems.hex_34.hex_62.Thm_PlaceboDiscontinuity_theorem_B_1
-- name    : PlaceboDiscontinuity.theorem_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:52.030302+00:00
-- url     : https://prove2.me/theorems/3462a968-1d93-53a3-bd58-e3e90f40f9f2
-- title:
--   Theorem B.1 — placebo identification under B.1-B.2 (corrected: sharp clause in h±(0,·) form; B.2 at the cutoff)
-- statement:
--   Theorem B.1 (pp. 41-42). Let Assumptions 1, 4 (continuity on $\mathcal D(\epsilon)\cup\{d^*\}$), 5, B.1 and B.2 (read at the cutoff, with $h_\pm(0,\cdot)$ bounded) hold. Under Assumption 3, $\tau_0=\big(\int h_+(0,w)\,dP(w\mid D=d^*)-\int h_-(0,w)\,dP(w\mid D=d^*)\big)/\lim_{\epsilon\downarrow0}[E[A\mid D=d^*+\epsilon]-E[A\mid D=d^*-\epsilon]]$. In the sharp design, $\tau_0=\int h_+(0,w)\,dP(w\mid D=d^*)-\int h_-(0,w)\,dP(w\mid D=d^*)$. If Assumption 6 also holds, these integrals are identified: every pair of bounded observed-data bridges satisfying Assumption B.2 gives the same integrals.
--
--   Differences from the source:
--   - encoding: conditioning on D = d (and on U = u, Z = z) through densities, at single points including d* → a pointwise family of Markov kernels (law of U given D = d; of Z given D, U; of U given D, Z; of the noise given D, Z, U) defined for every d, with coherent disintegrations, P(u | d, z) ≪ P(u | d), measurable structural maps, and observed variables equal to the structural maps (so Assumption 2a holds by construction); reason: Mathlib's conditional expectation is only a.e.-defined and says nothing at d*; these are the paper's density-based conditional laws (Assumption 2c, p. 9)
--   - reading: independences X ⫫ V | D, U "for all d ∈ D(ε), z ∈ Z(ε)" and P(Z ∈ Z(ε) | D ∈ D(ε)) = 1 → equalities of the pointwise conditional laws for every d ∈ D(ε), z ∈ Z(ε) and every u; Z(ε) carries the law of Z given D = d, U = u for every d ∈ D(ε) and u; reason: the paper quantifies the independences pointwise over d and z; for conditional laws at points, conditional independence is equality of these laws
--   - reading: Assumption 2c (overlap): f(u) > 0 ⇒ f(a, d, z | u) > 0 → for d ∈ D(ε) the laws of U given D = d and given D = d* are mutually absolutely continuous; the treatment coordinate a is not imposed; reason: positivity of the densities near d*, including d* (p. 9), is what the proofs use to move almost-sure statements between D = d and D = d*; f(a, d, z | u) > 0 for both values of a contradicts the sharp design, where A is a function of D
--   - reading: exclusion (Assumption 2d) "almost surely" → for every d ∈ D(ε), z ∈ Z(ε) and u, almost surely in the noise given D = d, Z = z, U = u; reason: the pointwise conditional-law reading of "almost surely"
--   - reading: Assumption 3: η_a ⫫ (η_y, U) | D = d → for every u, the law of (η_y, η_a) given D = d, U = u is the product of the law of η_y given D = d, U = u and the law of η_a given D = d; reason: the pointwise form of the independence, used for each U = u in Lemma 1c and step (II) of the proof of Lemma 2 (p. 35)
--   - correction: Assumption 4: d ↦ E[Y(a, D, U, η_y) | D = d, U = u] continuous for d ∈ D(ε), which excludes d* → continuous on D(ε) ∪ {d*}, with the potential outcomes integrable there and Y(1) − Y(0) integrable given D = d*; reason: the proof of Lemma 2 (p. 36) takes the limits at d*; Remark 1 and Figure 2 say "continuous at the cutoff". Literally the statement fails: Y(1, d*, U, η_y) = 1 and Y(a, d, U, η_y) = 0 otherwise satisfies Assumption 4 with τ₀ = 1 while every observable jump is 0
--   - reading: Definition 1: "η_a does not exist" → A(d, z, u, η_a) = a(d) for a function a of d alone; reason: p. 10: "In a sharp design, A is fully determined by D"
--   - encoding: bounded solution h₊ (h₋) of Assumption 5 → a measurable h bounded for t ∈ (0, ε) (resp. (−ε, 0)), the equation holding almost surely under the law of U given D = d; reason: measurability is needed for the integrals; the bound and the almost-sure quantifier are those of Assumption 5
--   - correction: Assumption B.2: continuity for d ∈ D_±(ε) only, and h_±(0, w) evaluated outside the domain of Assumption 5 → h_±(0, ·) bounded and continuity on D_±(ε) ∪ {d*}, the value at d* being E[h_±(0, W) | D = d*, U = u]; reason: step 2 of the proof (p. 43) passes to the limit at d* and evaluates h_±(0, ·); without this the values h_±(0, ·) in the conclusion are unconstrained
--   - reading: Assumption 6: for all d ∈ D(ε), z ∈ Z(ε), E{f(U) | D = d, Z = z} = 0 iff f(U) = 0 a.s. → for every d ∈ D(ε) and measurable f: if E[f(U) | D = d, Z = z] = 0 for every z ∈ Z(ε) then f(U) = 0 a.s. given D = d; reason: per single z the condition is unsatisfiable for non-degenerate U; completeness quantifies over z inside (Newey–Powell, p. 18); the converse direction is automatic
--   - encoding: E[Y | D = d, Z = z] → Y integrable given D = d, Z = z for d ∈ D(ε), z ∈ Z(ε); reason: the expectation is presupposed; this only excludes undefined cases
--   - reading: "the integrals of h₀ in the numerator are identified" → every pair of bounded observed-data bridges that also satisfies Assumption B.2 gives the same integrals of h_±(0, ·); reason: the observed-data equations do not constrain a solution at t = 0; Assumption B.2 ties h(0, ·) to the limit
--   - correction: sharp clause: τ₀ = lim_{ε↓0} ∫ h₊(ε, w) dP(w | D = d*) − lim_{ε↓0} ∫ h₋(−ε, w) dP(w | D = d*) → τ₀ = ∫ h₊(0, w) dP(w | D = d*) − ∫ h₋(0, w) dP(w | D = d*); reason: the printed limits need not exist under B.1 (W ⫫ D | U is dropped): with Y ≡ 0, sharp A = 1(D ≥ d*), W = η_w ~ N(0,1) given D = d ≠ d* and N(1,1) given D = d*, h₊(t, w) = sin(1/t) tanh(w), h₋ = 0, all hypotheses hold and τ₀ = 0, but ∫ h₊(ε, w) dP(w | D = d*) = c sin(1/ε) with c ≠ 0 has no limit; the corrected form is the fuzzy clause with denominator 1 and is what the proof (p. 43) shows (DISPROOF.md)
--   - encoding: lim_{ε↓0} … used as values → the limits are asserted to exist (Tendsto) and named; the U-wise jumps use limUnder with existence stated in the conclusion; reason: Lean convention; no instance changes
-- source:
--   arXiv:2507.12693v2, Theorem B.1, p. 41

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace PlaceboDiscontinuity

/-- Theorem B.1 (placebo identification under Assumptions B.1-B.2, pp. 41-42), with the bridges
extended boundedly to `t = 0` and Assumption B.2 read at the cutoff. Under Assumptions 1, 3, 4, 5,
B.1 and B.2, `τ₀ = (∫ h₊(0, w) dP(w | D = d*) − ∫ h₋(0, w) dP(w | D = d*)) /
lim_{ε↓0}[E[A | D = d* + ε] − E[A | D = d* − ε]]`; in the sharp design, under Assumptions 1, 4, 5,
B.1 and B.2, `τ₀ = ∫ h₊(0, w) dP(w | D = d*) − ∫ h₋(0, w) dP(w | D = d*)` (corrected from the
printed limit form); and with Assumption 6 these integrals are identified: every pair of bounded
observed-data bridges satisfying Assumption B.2 gives the same integrals. -/
theorem theorem_B_1 {𝒵 𝒰 𝒲 Hy Hw Ha : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒰]
    [MeasurableSpace 𝒲] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model 𝒵 𝒰 𝒲 Hy Hw Ha) (ε : ℝ) (hε : 0 < ε)
    (Zε : Set 𝒵) (hZ : M.IsPlaceboSupport ε Zε) (h1 : M.Assumption1) (hB1 : M.AssumptionB1 ε Zε)
    (h4 : M.Assumption4 ε) (hp hm : ℝ → 𝒲 → ℝ) (hbp : M.IsBridgePlus ε hp)
    (hbm : M.IsBridgeMinus ε hm) (hB2 : M.AssumptionB2 ε hp hm) :
    (M.Assumption3 ε →
      Tendsto (fun e => M.EA_D (M.dstar + e) - M.EA_D (M.dstar - e)) (𝓝[>] 0) (𝓝 M.jumpA) ∧
      M.tau0 = ((∫ w, hp 0 w ∂(M.lawW_D M.dstar)) - ∫ w, hm 0 w ∂(M.lawW_D M.dstar)) / M.jumpA) ∧
    (M.IsSharp ε →
      M.tau0 = (∫ w, hp 0 w ∂(M.lawW_D M.dstar)) - ∫ w, hm 0 w ∂(M.lawW_D M.dstar)) ∧
    (M.Assumption6 ε Zε → M.ObsIntegrable ε Zε →
      ∀ hp' hm' : ℝ → 𝒲 → ℝ, M.IsObsBridgePlus ε Zε hp' → M.IsObsBridgeMinus ε Zε hm' →
        M.AssumptionB2 ε hp' hm' →
          (∫ w, hp' 0 w ∂(M.lawW_D M.dstar)) = ∫ w, hp 0 w ∂(M.lawW_D M.dstar) ∧
          (∫ w, hm' 0 w ∂(M.lawW_D M.dstar)) = ∫ w, hm 0 w ∂(M.lawW_D M.dstar)) := by sorry

end PlaceboDiscontinuity
