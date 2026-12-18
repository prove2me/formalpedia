-- Prove2me | Theorems.hex_1e.hex_eb.Thm_AutobidInapprox_lemma_3_6
-- name    : AutobidInapprox.lemma_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:54:02.753012+00:00
-- url     : https://prove2.me/theorems/1eebe145-d222-57bc-ba0a-20c6e7a814bd
-- title:
--   Lemma 3.6 — label assignment gadget
-- statement:
--   For the label assignment gadget (5) with labels $L$, scale $\eta>0$, $M\ge1$ and any $K>0$:
--   1. for every label $\sigma$, the multipliers $m_\sigma=M$ and $m_{\sigma'}=1$ for $\sigma'\ne\sigma$ are part of an autobidding equilibrium;
--   2. every autobidding equilibrium $(m,x)$ satisfies either $m_\sigma\le\frac{M|L|+K}{|L|+K}$ for all $\sigma$, or there is $\sigma$ with $m_\sigma=M$ and $m_{\sigma'}\le1+\frac{M+|L|}{K}$ for every $\sigma'\ne\sigma$ (so the maximum multiplier is $M$ and the second highest is at most $1+(M+|L|)/K$).
--
--   Differences from the source:
--   - generalization: "K large enough" → every K > 0; reason: the proof (pp. 26-27) uses K only through the displayed bounds; the equal-multiplier computation and the RoS bound for the winner of item |Σ|+1 hold for every K > 0, and two multipliers equal to M are impossible for any K > 0 because their owners would pay M·ηK for a share of an item worth ηK while breaking even on their own items. The paper's choice K = 6M|Σ|/ε is a special case
--   - reading: "≈ 1 when K ≫ M" → omitted; the exact bounds are stated; reason: the approximations are commentary on the exact bounds
--   - reading: "the second highest multiplier is at most 1 + (M+|Σ|)/K" → some σ has m_σ = M and every other multiplier is at most 1 + (M+|L|)/K; reason: with the maximum attained at σ, the second highest multiplier is the largest of the others
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Lemma 3.6, pp. 12-13 (PDF 14-15); proof pp. 26-27 (PDF 28-29)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Lemma 3.6 (Label assignment)** (arXiv:2602.09110v1, pp. 12-13). For the valuation profile (5)
with scale `η > 0`, `M ≥ 1` and any `K > 0`:
* for every label `σ`, the multipliers `m_σ = M`, `m_{σ'} = 1` (`σ' ≠ σ`) are part of an
  autobidding equilibrium;
* every autobidding equilibrium satisfies one of: the maximum multiplier is at most
  `(M|L| + K)/(|L| + K)`; or the maximum multiplier is `M` and every other multiplier (hence the
  second highest one) is at most `1 + (M + |L|)/K`. -/
theorem lemma_3_6 {L : Type} [Fintype L] (η M K : ℝ) (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 < K) :
    (∀ σ : L, ∃ x : L → Option L → ℝ,
      (labelGadget L η M K).IsEquilibrium (fun σ' => if σ' = σ then M else 1) x) ∧
    ∀ (m : L → ℝ) (x : L → Option L → ℝ), (labelGadget L η M K).IsEquilibrium m x →
      (∀ σ, m σ ≤ (M * Fintype.card L + K) / (Fintype.card L + K)) ∨
      (∃ σ, m σ = M ∧ ∀ σ', σ' ≠ σ → m σ' ≤ 1 + (M + Fintype.card L) / K) := by sorry

end AutobidInapprox
