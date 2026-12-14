-- Prove2me | Theorems.hex_37.hex_43.Thm_PauliPureTomo_lemma_25
-- name    : PauliPureTomo.lemma_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:14.583417+00:00
-- url     : https://prove2.me/theorems/37439308-22ed-55c6-a3e3-426a8ee17396
-- title:
--   Lemma 25 — $\sqrt{A-B\cos(t-t_0)}$ is 1-Lipschitz, unimodal and 16-regularized
-- statement:
--   Let $H(t):=\sqrt{A-B\cos(t-t_0)}$ with $A\ge B\ge0$ and $B\le1$. Then
--
--   1. $H$ is $1$-Lipschitz on $\mathbb R$;
--   2. $H$ is unimodal (has at most one turning point) on every interval of length at most $\pi$;
--   3. $H$ is $16$-regularized on every interval of length at most $\pi$.
--
--   Differences from the source:
--   - reading: “unimodal on every interval of length at most $\pi$” → at most one turning point on every closed interval of length at most $\pi$ (`IsSingleTurnOn`: valley- or hill-shaped); reason: the paper never defines unimodal; its proof (p. 27) shows “at most one extremum in the interior”, and the valley reading is false ($\sqrt{A-B\cos t}$, $B>0$, peaks at $\pi$ inside $[\pi/2,3\pi/2]$)
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Lemma 25, pp. 26–27

import Mathlib
import Definitions.hex_20.hex_90.Def_PauliPureTomo_IsRegularizedOn

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo

/-- Lemma 25, arXiv:2601.04444v2, p. 26: `H(t) = √(A − B cos(t − t₀))` with `A ≥ B ≥ 0`,
`B ≤ 1` is 1-Lipschitz on `ℝ`, has at most one turning point ("unimodal") on every interval of
length at most `π`, and is 16-regularized on every interval of length at most `π`. -/
theorem lemma_25 (A B t₀ : ℝ) (hBA : B ≤ A) (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    LipschitzWith 1 (fun t => Real.sqrt (A - B * Real.cos (t - t₀))) ∧
    (∀ u w : ℝ, 0 ≤ w → w ≤ Real.pi →
      IsSingleTurnOn (fun t => Real.sqrt (A - B * Real.cos (t - t₀))) (Set.Icc u (u + w))) ∧
    (∀ u w : ℝ, 0 ≤ w → w ≤ Real.pi →
      IsRegularizedOn 16 (fun t => Real.sqrt (A - B * Real.cos (t - t₀))) (Set.Icc u (u + w))) := by sorry

end PauliPureTomo
