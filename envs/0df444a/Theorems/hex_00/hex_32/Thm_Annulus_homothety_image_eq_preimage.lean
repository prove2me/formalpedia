-- Prove2me | Theorems.hex_00.hex_32.Thm_Annulus_homothety_image_eq_preimage
-- name    : Annulus.homothety_image_eq_preimage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:12:35.540595+00:00
-- url     : https://prove2.me/theorems/00325730-31dc-51cb-b35c-3c1cfb9629d9
-- title:
--   Annulus: homothety image eq preimage
-- statement:
--   The Annulus construction uses the homothety image eq preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cone.lean#L22-L32
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Overlap/Cone.lean#L22-L32

module
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
public import Definitions.hex_a8.hex_38.Def_PlanksLean_Overlap_Cone
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus

theorem Annulus.homothety_image_eq_preimage (v : Plane) {t : ℝ} (ht : t ≠ 0) (K : Set Plane) :
    AffineMap.homothety v t '' K = AffineMap.homothety v t⁻¹ ⁻¹' K := by sorry
