-- Prove2me | Theorems.hex_22.hex_1a.Thm_lintegral_ofReal_ball
-- name    : lintegral_ofReal_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:11:55.542156+00:00
-- url     : https://prove2.me/theorems/221a5c40-e36b-5a7f-a11c-42eb215aec77
-- title:
--   lintegral of Real ball: lintegral of Real ball
-- statement:
--   The lintegral of Real ball construction uses the lintegral of Real ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8914-L8920
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8914-L8920

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem lintegral_ofReal_ball {F : ℂ → ℝ} (hF : ∀ z, 0 ≤ F z) (hFi : IntegrableOn F (ball 0 1))
    (hF0 : ∀ z ∉ ball (0 : ℂ) 1, F z = 0) :
    ∫⁻ z, ENNReal.ofReal (F z) = ENNReal.ofReal (∫ z in ball (0 : ℂ) 1, F z) := by sorry
