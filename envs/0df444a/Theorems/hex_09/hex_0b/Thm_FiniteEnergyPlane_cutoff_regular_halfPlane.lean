-- Prove2me | Theorems.hex_09.hex_0b.Thm_FiniteEnergyPlane_cutoff_regular_halfPlane
-- name    : FiniteEnergyPlane.cutoff_regular_halfPlane
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T11:28:08.538181+00:00
-- url     : https://prove2.me/theorems/090ba341-cfa1-5a97-96a6-2a37f5eaaa94
-- title:
--   Regularity of cut-off maps that are C^1 up to the real axis
-- statement:
--   Let $E$ be a finite-dimensional real vector space, $q\in[0,\infty]$, $x_0\in\mathbb R$, $r>0$. Let $f:\mathbb C\to E$ be of class $C^1$ on $B^+=B(x_0,r)\cap\{\operatorname{Im}z\ge0\}$ (up to the real axis, in the sense of derivatives within $B^+$), and let $\beta:\mathbb C\to\mathbb R$ be $C^1$ with $\operatorname{tsupport}\beta\subseteq B(x_0,r)$. Then $\xi=\beta f$
--   1. has compact support,
--   2. is continuous on $\{\operatorname{Im}z\ge0\}$,
--   3. is $C^1$ on $H=\{\operatorname{Im}z>0\}$, and
--   4. for every $e\in\mathbb C$, the directional derivative $z\mapsto D\xi(z)e$ lies in $L^q(H)$.
--
--   Role: packages the hypotheses needed to apply half-plane estimates (with only interior differentiability) to cut-offs of maps that are smooth up to the boundary.
--
--   **Formalization Note** $C^1$ on $B^+$ is `ContDiffOn ℝ 1 f (ball (x₀ : ℂ) r ∩ {z | 0 ≤ z.im})`; $D\xi(z)e$ is `fderiv ℝ (fun y => β y • f y) z e`; $L^q(H)$ membership is `MemLp … q (volume.restrict {z | 0 < z.im})`.
-- source:
--   Standard

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- Regularity of a cut-off map on the closed upper half-plane. Let `x₀` be real, `r > 0`, and let
`f` be `C¹` on `B(x₀, r) ∩ {Im z ≥ 0}` (up to the real axis), and `β` a real `C¹` function with
`tsupport β ⊆ B(x₀, r)`. Then `β f` has compact support, is continuous on `{Im z ≥ 0}`, is `C¹` on
`{Im z > 0}`, and each directional derivative `D(β f)(·) e` lies in `L^q` of `{Im z > 0}` for every
exponent `q`. -/
theorem cutoff_regular_halfPlane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (q : ℝ≥0∞) (x₀ r : ℝ) (hr : 0 < r) (f : ℂ → E)
    (hf : ContDiffOn ℝ 1 f (ball (x₀ : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}))
    (β : ℂ → ℝ) (hβ : ContDiff ℝ 1 β) (hβs : tsupport β ⊆ ball (x₀ : ℂ) r) :
    HasCompactSupport (fun z => β z • f z) ∧
      ContinuousOn (fun z => β z • f z) {z : ℂ | 0 ≤ z.im} ∧
      ContDiffOn ℝ 1 (fun z => β z • f z) {z : ℂ | 0 < z.im} ∧
      ∀ e : ℂ, MemLp (fun z => fderiv ℝ (fun y => β y • f y) z e) q
        (volume.restrict {z : ℂ | 0 < z.im}) := by
  sorry

end FiniteEnergyPlane
