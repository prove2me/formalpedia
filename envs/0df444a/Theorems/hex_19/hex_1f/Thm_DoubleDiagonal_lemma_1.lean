-- Prove2me | Theorems.hex_19.hex_1f.Thm_DoubleDiagonal_lemma_1
-- name    : DoubleDiagonal.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:22:52.043015+00:00
-- url     : https://prove2.me/theorems/191f4b0a-78c6-5dc4-b8e9-31e9feeda358
-- title:
--   Lemma 1 — GTE equals the drop in total steady-state availability
-- statement:
--   In the mean field market (with its standing conditions) with $\tau_j=1$ for all $j$ (Assumption 1), let $\tilde P\ge0$ be the treatment propensities, $s^*_{control}$ a steady state under $P$ and $s^*_{treatment}$ a steady state under $\tilde P$. Then $GTE=\sum_j s^*_{control,j}-\sum_j s^*_{treatment,j}$ (7).
--
--   Differences from the source:
--   - reading: steady state s* characterized by the zero-net-flow equation (4) → solution of (4) with 0 ≤ s_j ≤ ρ_j; reason: s_j is the available part of the listing mass ρ_j (§3.1), so a steady state of the dynamics is a physical state
-- source:
--   arXiv:2610.41294v1, Lemma 1, p. 5 (PDF 5)

import Mathlib
import Definitions.hex_1e.hex_b7.Def_DoubleDiagonal_Market
import Definitions.hex_5d.hex_35.Def_DoubleDiagonal_GlobalTreatmentEffect

namespace DoubleDiagonal

open scoped BigOperators

/-- Lemma 1 (arXiv:2610.41294v1, p. 5).  In the mean field market with `τ = 1`
(Assumption 1), the global treatment effect equals the total steady-state available inventory
under control minus that under treatment. -/
theorem lemma_1 {ι κ : Type*} [Fintype ι] [Fintype κ] (M : MeanFieldMarket ι κ)
    (Ptilde : ι → κ → ℝ) (hM : M.WellFormed) (hPt : ∀ i j, 0 ≤ Ptilde i j)
    (hτ : ∀ j, M.τ j = 1) (sControl sTreatment : κ → ℝ)
    (hC : M.IsSteadyState sControl)
    (hT : (M.withPropensity Ptilde).IsSteadyState sTreatment) :
    M.globalTreatmentEffect Ptilde sControl sTreatment =
      ∑ j, sControl j - ∑ j, sTreatment j := by sorry

end DoubleDiagonal
