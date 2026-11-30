-- Prove2me | Theorems.hex_0b.hex_3e.Thm_image_mul_ofReal_sphere
-- name    : image_mul_ofReal_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:50.736126+00:00
-- url     : https://prove2.me/theorems/0b3e391a-5433-5d5d-88d9-d745dc5b0d9d
-- title:
--   image mul of Real sphere: image mul of Real sphere
-- statement:
--   The image mul of Real sphere construction uses the image mul of Real sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7413-L7418
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7413-L7418

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem image_mul_ofReal_sphere {r : ℝ} (hr : 0 < r) :
    (fun η : ℂ => (r : ℂ) * η) '' sphere 0 1 = sphere 0 r := by sorry
