-- Prove2me | Theorems.hex_48.hex_88.Thm_HarrisonReimanRBM_Orthant_condExp_indicator_freeze
-- name    : HarrisonReimanRBM.Orthant.condExp_indicator_freeze
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:18:43.124236+00:00
-- url     : https://prove2.me/theorems/4888d1fd-dafb-5ed5-9f6f-ca22f57841a8
-- title:
--   Conditional probability of a function of a measurable and an independent variable
-- statement:
--   Let $(\Omega,\mathcal F,P)$ be a probability space and $\mathcal G\subseteq\mathcal F$ a sub-$\sigma$-algebra. Let $U:\Omega\to\alpha$ be $\mathcal G$-measurable and $V:\Omega\to\beta$ be measurable and independent of $\mathcal G$, and let $S\subseteq\alpha\times\beta$ be measurable. Then
--
--   $$P\big[(U,V)\in S\,\big|\,\mathcal G\big](\omega)=P\big(\{\omega' : (U(\omega),V(\omega'))\in S\}\big)=\mu_V\{v:(U(\omega),v)\in S\}\quad\text{for }P\text{-a.e. }\omega,$$
--
--   where $\mu_V=P\circ V^{-1}$ is the law of $V$.
--
--   This "freezing" lemma turns the regeneration identity (11) into the Markov property: conditionally on $\mathcal F_s$ one may freeze the $\mathcal F_s$-measurable state $Z(s)$ and integrate over the independent future Brownian increments.
-- source:
--   Harrison & Reiman, Reflected Brownian Motion on an Orthant, Ann. Probab. 9(2) (1981) 302-308, https://doi.org/10.1214/aop/1176994471, p. 305, proof of Corollary 1

import Mathlib

namespace HarrisonReimanRBM.Orthant

open MeasureTheory ProbabilityTheory

theorem condExp_indicator_freeze {Ω α β : Type} {m mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {U : Ω → α} (hU : Measurable[m] U) {V : Ω → β} (hV : Measurable V)
    (hind : Indep m (MeasurableSpace.comap V inferInstance) P)
    {S : Set (α × β)} (hS : MeasurableSet S) :
    P[Set.indicator {ω | (U ω, V ω) ∈ S} (fun _ => (1 : ℝ)) | m]
      =ᵐ[P] fun ω => ((P.map V) {v | (U ω, v) ∈ S}).toReal := by sorry

end HarrisonReimanRBM.Orthant
