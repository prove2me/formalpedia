-- Prove2me | Theorems.hex_03.hex_92.Thm_hasDerivAt_exp_mul_const
-- name    : hasDerivAt_exp_mul_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:29.647132+00:00
-- url     : https://prove2.me/theorems/0392df4a-4fb2-5c27-9017-80375573d07a
-- title:
--   has Deriv At exp mul const: has Deriv At exp mul const
-- statement:
--   The has Deriv At exp mul const construction uses the has Deriv At exp mul const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2446-L2449
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2446-L2449

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {g : ℂ → ℂ}

theorem hasDerivAt_exp_mul_const (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => cexp (θ * I) * c) (cexp (θ * I) * I * c) θ := by sorry
