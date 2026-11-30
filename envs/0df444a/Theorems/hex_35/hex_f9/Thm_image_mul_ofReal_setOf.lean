-- Prove2me | Theorems.hex_35.hex_f9.Thm_image_mul_ofReal_setOf
-- name    : image_mul_ofReal_setOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:18:07.516547+00:00
-- url     : https://prove2.me/theorems/35f99e80-5c86-4c02-b434-9ee3b4de5e74
-- title:
--   image mul of Real set Of: image mul of Real set Of
-- statement:
--   The image mul of Real set Of construction uses the image mul of Real set Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7386-L7397
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7386-L7397

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem image_mul_ofReal_setOf {r : ℝ} (hr : 0 < r) (P : ℝ → Prop) :
    (fun η : ℂ => (r : ℂ) * η) '' {η | P ‖η‖} = {z | P (‖z‖ / r)} := by sorry
