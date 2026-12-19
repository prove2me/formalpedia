-- Prove2me | Theorems.hex_44.hex_68.Thm_DecompCommonAgency_lemma_2
-- name    : DecompCommonAgency.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:10.311437+00:00
-- url     : https://prove2.me/theorems/446850bd-2264-5d9f-b61a-ed13ca070bb6
-- title:
--   Lemma 2 -- envelope identity and kink contrapositive (corrected: interior one-sided derivatives)
-- statement:
--   An attained absolutely continuous envelope obeys the derivative identity and integral formula, and a strict gap between one-sided derivatives precludes differentiability of the value.
--   Differences from the source:
--   - reading: the displayed formula repeats the endpoint symbol -> the lower integration endpoint is `a`; reason: this is the only reading compatible with the integral identity.
--   - correction: the source asks for one-sided derivatives at the endpoints although its functions are defined only on the closed interval -> Lean asks for them at interior points; reason: ordinary two-sided-domain one-sided derivatives are not defined at both endpoints without extending the functions.
--   - encoding: the derivative integral is written without a domain guard -> interval integrability is an explicit conclusion; reason: prevents Lean's non-integrable interval integral from becoming zero without narrowing the hypotheses.
-- source:
--   arXiv:2604.23971v1, Lemma 2, Online Appendix p. 1 (PDF 48)

import Definitions.hex_48.hex_4f.Def_DecompCommonAgency_Model
import Definitions.hex_0c.hex_39.Def_DecompCommonAgency_StaticPayoff
import Definitions.hex_50.hex_b2.Def_DecompCommonAgency_HasRightDerivAt
import Definitions.hex_dd.hex_b3.Def_DecompCommonAgency_otherPrincipal
import Definitions.hex_ea.hex_c8.Def_DecompCommonAgency_Bundle
import Definitions.hex_3e.hex_d4.Def_DecompCommonAgency_GeneralModel

namespace DecompCommonAgency

open MeasureTheory Set Filter Topology
open scoped BigOperators

universe uι uT uO uX uJ

theorem lemma_2 {X : Type uX} (a b : ℝ) (f : X → ℝ → ℝ)
    (xstar : ℝ → X) (V : ℝ → ℝ)
    (hab : a ≤ b)
    (henv : IsAttainedEnvelope f xstar V a b)
    (hone : ∀ x t, t ∈ Ioo a b → ∃ dplus dminus,
      HasRightDerivAt (f x) dplus t ∧ HasLeftDerivAt (f x) dminus t ∧ dminus ≤ dplus)
    (hV : AbsolutelyContinuousOnInterval V a b) :
    (∀ t ∈ Ioo a b, DifferentiableAt ℝ V t →
      DifferentiableAt ℝ (f (xstar t)) t ∧ deriv V t = deriv (f (xstar t)) t) ∧
    (IntervalIntegrable (fun s => deriv (f (xstar s)) s) volume a b ∧
      ∀ t ∈ Icc a b, V t = V a + ∫ s in a..t, deriv (f (xstar s)) s) ∧
    (∀ t ∈ Ioo a b, ∀ dplus dminus,
      HasRightDerivAt (f (xstar t)) dplus t →
      HasLeftDerivAt (f (xstar t)) dminus t →
      dminus < dplus → ¬ DifferentiableAt ℝ V t) := by sorry

end DecompCommonAgency
