-- Prove2me | Theorems.hex_18.hex_dd.Thm_SqueezeSense_theorem_54
-- name    : SqueezeSense.theorem_54
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:35.060491+00:00
-- url     : https://prove2.me/theorems/18dd8f12-01a8-5a89-b828-1aaeca969023
-- title:
--   Theorem 54 — lower bound $(T/3)(5/2)^T$ for unit-time readout at $z=1$
-- statement:
--   Consider the CV Learning Parity problem with no squeezing, $z=1$. Suppose the learner performs unit-time readout: on every complete unit-time interval it prepares a fresh vacuum state, lets it interact for that interval, and performs a position homodyne measurement, so that the outcomes are $R_i\sim\mathcal N[m_i,1/2]$ (I1); it keeps the full real-valued outcomes and may apply any classical post-processing. Any such protocol that solves Problem 14 with success probability at least $2/3$ uses sensing time
--   $$T_{\mathrm{sensing}}\ge\frac T3\Big(\frac52\Big)^T\qquad\text{(I29)}.$$
--
--   Differences from the source:
--   - reading: unit-time readout protocol on the pulsed signal (fresh vacuum, one complete unit interval, position homodyne) → its outcome law: R_i ∼ N[m_i, 1/2] independently given the signal, for the first L unit bins (I1); reason: (I1) is exactly the paper's description of these outcomes, for every pulse shape
--   - encoding: sensing time T_sensing → the number L of complete unit bins read (L ≤ T_sensing); reason: a readout protocol uses only complete unit intervals; the bound on L implies the bound on T_sensing
--   - encoding: arbitrary classical post-processing → a measurable randomized decision rule δ(R, s̃) ∈ [0, 1] with Σ_s̃ δ(R, s̃) ≤ 1; reason: randomized decisions are Markov kernels to answers
-- source:
--   arXiv:2609.38678v1, Theorem 54, p. 109

import Mathlib
import Definitions.hex_f5.hex_b8.Def_SqueezeSense_Basic
import Definitions.hex_13.hex_d4.Def_SqueezeSense_Signal
import Definitions.hex_b0.hex_c0.Def_SqueezeSense_GaussProtocol
import Definitions.hex_30.hex_56.Def_SqueezeSense_Protocols

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Theorem 54 (lower bound for unit-time readout): for the CV Learning Parity problem with `z = 1`,
a unit-time readout protocol reads the first `L` complete unit bins (fresh vacuum, one unit of
evolution, position homodyne: outcomes `R_i ∼ N[m_i, 1/2]`, (I1)) and applies an arbitrary
randomized classical post-processing `δ` (`δ(R, s̃)` = probability of answering `s̃`). If it solves
Problem 14 with success probability at least `2/3`, then `T_sensing = L ≥ (T/3)(5/2)^T` (I29). -/
theorem theorem_54 (T : ℕ) (hT : 1 ≤ T) (L : ℕ) (δ : (Fin L → ℝ) → (Fin T → Bool) → ENNReal)
    (hδ : ∀ a, Measurable fun R => δ R a) (hδ1 : ∀ R, ∑ a, δ R a ≤ 1)
    (hsol : ∀ s : Fin T → Bool,
      (2 / 3 : ENNReal) ≤ ∫⁻ R, δ R s ∂(unitReadoutLaw L (blockSignal T (parityLaw T s)))) :
    (T : ℝ) / 3 * (5 / 2 : ℝ) ^ T ≤ L := by sorry

end SqueezeSense
