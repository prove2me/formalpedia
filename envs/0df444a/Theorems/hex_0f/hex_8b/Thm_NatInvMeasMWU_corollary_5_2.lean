-- Prove2me | Theorems.hex_0f.hex_8b.Thm_NatInvMeasMWU_corollary_5_2
-- name    : NatInvMeasMWU.corollary_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:09.922224+00:00
-- url     : https://prove2.me/theorems/0f8b63ce-b258-5d9f-9f60-e57929b564b0
-- title:
--   Corollary 5.2 — space averages of affine, convex and concave observables for the MWU map
-- statement:
--   Let $a>0$, $b\in(0,1)$ and $O$ continuous on $[0,1]$. (1) If $O$ is affine on $[0,1]$ and $x\in(0,1)$, there is a probability measure $\mu$ on $[0,1]$ with $\mu(\omega(x,f_{MW}))=1$, $f_{MW}$-invariant, with $\int O\,d\mu=O(b)$. (2) If $\mu$ is an $f_{MW}$-invariant probability measure on $[0,1]$ with $\mu(\{0,1\})=0$, then $\int O\,d\mu\ge O(b)$ for convex $O$ and $\int O\,d\mu\le O(b)$ for concave $O$.
--
--   Differences from the source:
--   - generalization: (1) there exists a probability measure μ on ω(x,f_MW) with ∫O dμ = O(b) → such a measure that is moreover f_MW-invariant; reason: Theorem 4.1, which the paper invokes, yields an invariant measure; dropping the extra clause gives the source
--   - reading: O linear/affine on [0,1] → O convex and concave on [0,1]; reason: on an interval these are the affine functions
--   - reading: Section 5 parameters a = N ln(1/(1−ε)) > 0, b = β ∈ (0,1) fixed in Section 5.1 → explicit binders 0 < a, 0 < b, b < 1; reason: the standing model assumptions of Section 5.1 (p. 8), stated where the corollary uses them
--   - encoding: invariance μ(f⁻¹A) = μ(A) for every Borel A → Mathlib MeasurePreserving f μ μ (f measurable and map f μ = μ); reason: f is continuous, hence Borel measurable, so the measurability clause excludes nothing
--   - encoding: Borel measures on [0,1] and Lebesgue measure on [0,1] → measures on the subtype unitInterval = Icc 0 1, with volume the restricted Lebesgue measure; reason: same σ-algebra and same measures; f_MW is the restriction fMWI of the real formula, which maps [0,1] into itself
--   - encoding: O : [0,1] → ℝ → O : ℝ → ℝ with continuity, convexity and concavity required only on [0,1]; reason: every function on [0,1] extends to ℝ, and the statement only evaluates O on [0,1]
-- source:
--   arXiv:2607.21805v1, Corollary 5.2, p. 9 (PDF 10)

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory

namespace NatInvMeasMWU

/-- **Corollary 5.2** (arXiv:2607.21805v1, p. 9 (PDF 10)). Let `a > 0`, `b ∈ (0,1)` and let
`O : [0,1] → ℝ` be continuous.
1. If `O` is affine (convex and concave) on `[0,1]` and `x ∈ (0,1)`, there is a probability measure
   `μ` on `ω(x, f_MW)` (`μ(ω(x, f_MW)) = 1`), which is moreover `f_MW`-invariant, with
   `∫ O dμ = O(b)`.
2. If `μ` is an `f_MW`-invariant probability measure on `[0,1]` with `μ({0,1}) = 0`, then
   `∫ O dμ ≥ O(b)` when `O` is convex and `∫ O dμ ≤ O(b)` when `O` is concave. -/
theorem corollary_5_2 (a b : ℝ) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) (O : ℝ → ℝ)
    (hO : ContinuousOn O unitInterval) :
    (∀ x : unitInterval, 0 < (x : ℝ) → (x : ℝ) < 1 →
      ConvexOn ℝ unitInterval O → ConcaveOn ℝ unitInterval O →
      ∃ μ : Measure unitInterval, IsProbabilityMeasure μ ∧ μ (omegaLim (fMWI a b) x) = 1 ∧
        MeasurePreserving (fMWI a b) μ μ ∧ ∫ t, O t ∂μ = O b) ∧
    (∀ μ : Measure unitInterval, IsProbabilityMeasure μ → MeasurePreserving (fMWI a b) μ μ →
      μ {t | (t : ℝ) = 0 ∨ (t : ℝ) = 1} = 0 →
      (ConvexOn ℝ unitInterval O → O b ≤ ∫ t, O t ∂μ) ∧
      (ConcaveOn ℝ unitInterval O → ∫ t, O t ∂μ ≤ O b)) := by sorry

end NatInvMeasMWU
