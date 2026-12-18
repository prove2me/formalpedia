-- Prove2me | Theorems.hex_3d.hex_59.Thm_UnstructuredDemand_aggregate_only_bias_corrected_limit
-- name    : UnstructuredDemand.aggregate_only_bias_corrected_limit
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:27:05.760145+00:00
-- url     : https://prove2.me/theorems/3d59e135-6ce1-5dbe-abb5-892d5c2ffa7f
-- title:
--   Proposition 3 — aggregate-only normal limit
-- statement:
--   Under the Case 1 standing aggregate-data conditions and Assumption 2, if gammaHat - gamma0 = o_p(T^(-1/4)), then the aggregate-only estimator (10) satisfies sqrt(T)(kappaHat_bc-kappa0) ->d N(0,Vbc), where Vbc is (27) with H=G'V^(-1)G.
--
--   Differences from the source:
--   - encoding: aggregate variables are independent across markets and k_t, Z_t xi_hat_t are random functions of market t data → markets are i.i.d. through marketState and k_t, Z_t xi_hat_t are one fixed measurable functional of market t's state; reason: explicit rendering of the Section 6.1 standing sampling assumption (p. 34)
--   - encoding: ->d N(0, V) → stable convergence relative to the trivial sigma-algebra {empty, Omega} (scalar CDFs at continuity points; Cramer-Wold projections for vectors), with the limit specified by its characteristic function; reason: the paper defines convergence in distribution as this special case of its stable-convergence definition (p. 35)
--   - encoding: the source writes asymptotic sequences and their limit random variables → the sequence and limit live on one probability space; probabilities of events defined by the sequence are outer probabilities, so no measurability of the estimator is presupposed; reason: for measurable random variables this is literally the printed event probability
-- source:
--   arXiv:2601.05374v2, Proposition 3, p. 37 (PDF 38)

import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1

set_option autoImplicit false

open MeasureTheory

namespace UnstructuredDemand

/-- Proposition 3, arXiv:2601.05374v2, p. 37 (PDF 38): the aggregate-only
correction is asymptotically normal, with (27) specialized to `H = G'V⁻¹G`. -/
theorem aggregate_only_bias_corrected_limit
    {Ω : Type*} [MeasurableSpace Ω] (dγ dz dm dMarket τ : ℕ)
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA2 : Case1Assumption2 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0)
      (inversePowerRate (1 / 4))) :
    ∃ Z : Ω → ℝ,
      InDistribution μ
        (fun n w ↦ Real.sqrt n *
          (case1AggregateBiasCorrected E n w - case1Kappa0 E μ)) Z ∧
      IsCenteredNormal μ Z (case1AggregateVariance E μ) := by sorry

end UnstructuredDemand
