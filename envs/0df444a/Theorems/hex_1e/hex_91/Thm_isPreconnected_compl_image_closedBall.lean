-- Prove2me | Theorems.hex_1e.hex_91.Thm_isPreconnected_compl_image_closedBall
-- name    : isPreconnected_compl_image_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:52.365988+00:00
-- url     : https://prove2.me/theorems/1e918e46-beb3-53a4-b4c4-4a33f78a4b6f
-- title:
--   is Preconnected compl image closed Ball: is Preconnected compl image closed Ball
-- statement:
--   The is Preconnected compl image closed Ball construction uses the is Preconnected compl image closed Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4769-L4853
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4769-L4853

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Metric Complex Filter Topology

theorem isPreconnected_compl_image_closedBall (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : IsPreconnected (F '' closedBall 0 r)ᶜ := by sorry
