-- Prove2me | Theorems.hex_02.hex_e0.Thm_NullConeGravity_finite_area_gibbs_entropy
-- name    : NullConeGravity.finite_area_gibbs_entropy
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-29T22:34:38.374231+00:00
-- url     : https://prove2.me/theorems/02e0bd2b-3053-5ba7-8733-8da91387834c
-- title:
--   Finite area Gibbs entropy in Chandrasekaran Eq. (5.50)
-- statement:
--   On a nonempty finite area eigenbasis, with dimensionless eigenvalues s_i and p_i = exp(-s_i)/Z, the partition sum Z is positive, the probabilities sum to one, and their entropy is the mean of s plus log Z.
-- source:
--   https://arxiv.org/html/2611.34924v1#S5.E50

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Definitions.hex_a3.hex_20.Def_FuchsThesis_Types_entropy

theorem NullConeGravity.finite_area_gibbs_entropy {ι : Type*} [Fintype ι] [Nonempty ι] (s : ι → ℝ) :
    let Z := ∑ i, Real.exp (-s i)
    let p := fun i => Real.exp (-s i) / Z
    0 < Z ∧ (∑ i, p i) = 1 ∧
      FuchsThesis.Types.entropy p = (∑ i, p i * s i) + Real.log Z := by
  sorry
