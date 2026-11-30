-- Prove2me | Theorems.hex_09.hex_7a.Thm_summable_norm_cf
-- name    : summable_norm_cf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:54:33.514233+00:00
-- url     : https://prove2.me/theorems/097aa7c2-8813-5f03-9dad-23e02d185c11
-- title:
--   summable norm cf: summable norm cf
-- statement:
--   The summable norm cf construction uses the summable norm cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2282-L2292
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2282-L2292

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem summable_norm_cf {f f' : ℝ → ℂ} (hf : ∀ θ, HasDerivAt f (f' θ) θ) (hf' : Continuous f')
    (hper : f (2 * π) = f 0) {B : ℝ} (hB : ∀ θ, ‖f' θ‖ ≤ B) :
    Summable fun m => ‖cf f m‖ := by sorry
