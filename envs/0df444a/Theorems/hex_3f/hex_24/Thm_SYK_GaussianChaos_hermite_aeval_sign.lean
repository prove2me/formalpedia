-- Prove2me | Theorems.hex_3f.hex_24.Thm_SYK_GaussianChaos_hermite_aeval_sign
-- name    : SYK.GaussianChaos.hermite_aeval_sign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:16.142488+00:00
-- url     : https://prove2.me/theorems/3f24df7d-3041-59e0-a079-094b8fbbf04b
-- title:
--   Gaussian Chaos: hermite aeval sign
-- statement:
--   The Gaussian Chaos construction uses the hermite aeval sign property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Basic.lean#L67-L72
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/Basic.lean#L67-L72

module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos

theorem SYK.GaussianChaos.hermite_aeval_sign (n : ℕ) (c x : ℝ) (hc : c = 1 ∨ c = -1) :
    Polynomial.aeval (c * x) (Polynomial.hermite n) =
      c ^ n * Polynomial.aeval x (Polynomial.hermite n) := by sorry
