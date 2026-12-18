-- Prove2me | Theorems.hex_3e.hex_83.Thm_DoubleDiagonal_lemma_2
-- name    : DoubleDiagonal.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:23:59.467006+00:00
-- url     : https://prove2.me/theorems/3e8306cd-9346-52a0-a5b8-71d4bcd28e31
-- title:
--   Lemma 2 — normalized availability difference equals the DD estimator
-- statement:
--   In the mean field market (with its standing conditions) with $\tau_j=1$ (Assumption 1), treatment propensities $\tilde P\ge0$, customer treatment probability $\alpha_C\in[0,1]$ and listing treatment probability $\alpha_L\in(0,1)$, at every steady state $s$ of the experimental market: $\frac1{1-\alpha_L}\sum_j s_{(j,0)}-\frac1{\alpha_L}\sum_j s_{(j,1)}=\frac{Q_{11}+Q_{01}}{\alpha_L}-\frac{Q_{10}+Q_{00}}{1-\alpha_L}$ (19), with $Q_{dz}$ the cohort booking rates (12) at $s$.
--
--   Differences from the source:
--   - reading: steady state s* characterized by the zero-net-flow equation (4) → solution of (4) with 0 ≤ s_j ≤ ρ_j; reason: s_j is the available part of the listing mass ρ_j (§3.1), so a steady state of the dynamics is a physical state
-- source:
--   arXiv:2610.41294v1, Lemma 2, p. 8 (PDF 8)

import Mathlib
import Definitions.hex_1e.hex_b7.Def_DoubleDiagonal_Market
import Definitions.hex_55.hex_0f.Def_DoubleDiagonal_Experiment
import Definitions.hex_4c.hex_f7.Def_DoubleDiagonal_DDEstimator

namespace DoubleDiagonal

open scoped BigOperators

/-- Lemma 2 (arXiv:2610.41294v1, p. 8).  In the mean field market with `τ = 1`
(Assumption 1), at any steady state `s` of the two-sided randomized experiment with listing
treatment probability `α_L ∈ (0, 1)`, the normalized difference of control and treated listing
availabilities equals the Double Diagonal estimator (20) of the cohort booking rates (12). -/
theorem lemma_2 {ι κ : Type*} [Fintype ι] [Fintype κ] (M : MeanFieldMarket ι κ)
    (Ptilde : ι → κ → ℝ) (αC αL : ℝ) (hM : M.WellFormed) (hPt : ∀ i j, 0 ≤ Ptilde i j)
    (hτ : ∀ j, M.τ j = 1) (hαC : αC ∈ Set.Icc (0 : ℝ) 1) (hαL : αL ∈ Set.Ioo (0 : ℝ) 1)
    (s : κ × Fin 2 → ℝ) (hs : (M.experimentMarket Ptilde αC αL).IsSteadyState s) :
    1 / (1 - αL) * ∑ j, s (j, 0) - 1 / αL * ∑ j, s (j, 1) =
      ddEstimator αL (M.cohortBookingRate Ptilde αC αL s) := by sorry

end DoubleDiagonal
