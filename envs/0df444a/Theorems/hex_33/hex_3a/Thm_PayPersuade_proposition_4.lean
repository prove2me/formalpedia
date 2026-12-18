-- Prove2me | Theorems.hex_33.hex_3a.Thm_PayPersuade_proposition_4
-- name    : PayPersuade.proposition_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:45.367822+00:00
-- url     : https://prove2.me/theorems/333ad509-d30c-5838-a3c1-febd8ee3f53f
-- title:
--   Proposition 4 — nontrivial and incentivizable iff strictly sequenced
-- statement:
--   In the i.i.d. model, with Receiver's outside option normalized to U(μ₀) = 0 (as §5.2 assumes), primitives are nontrivial and incentivizable at μ₀ if and only if transfers are strictly sequenced at μ₀.
--
--   Differences from the source:
--   - encoding: the i.i.d. base model of §2 (no exogenous public signal) → an environment with signal space Unit and M̄(θ) = μ₀ for every θ; reason: with a one-point signal space the Bayes-rule version is forced to be the identity, so this is exactly the base model
--   - encoding: V and F(0, μ₀) are the (FE) solution and its maximizers → V is the sequential value sup{V(σ) : σ obedient at μ₀, U(σ) ≥ ū}; F(0, μ₀) are the (FE) maximizers for this V; V′₊ is derivWithin on [ū, ∞); reason: by Lemma 1 (1) the (FE) solution equals the sequential value in the i.i.d. setting of §5
--   - encoding: "normalize the value of the outside option to Receiver, so that U(μ₀) = 0" → hypothesis noInfoValue μ₀ = 0; reason: the standing normalization of §5.2 as a binder
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Proposition 4, p. 20

import Definitions.hex_01.hex_6b.Def_PayPersuade_Uniform

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Proposition 4 (arXiv:2503.06007v6, p. 20). With i.i.d. states and Receiver's outside option
normalized to `U(μ₀) = 0`, primitives are nontrivial and incentivizable at `μ₀` if and only if
transfers are strictly sequenced at `μ₀`. -/
theorem proposition_4 {Θ A : Type*} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    (E : Env Θ A Unit) (μ₀ : Belief Θ) (hiid : E.IsIID μ₀) (hnorm : E.noInfoValue μ₀ = 0) :
    (Nontrivial E μ₀ ∧ Incentivizable E μ₀) ↔ StrictlySequenced E μ₀ := by sorry

end PayPersuade
