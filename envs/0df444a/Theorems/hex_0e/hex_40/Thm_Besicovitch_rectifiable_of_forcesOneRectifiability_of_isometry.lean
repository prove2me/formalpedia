-- Prove2me | Theorems.hex_0e.hex_40.Thm_Besicovitch_rectifiable_of_forcesOneRectifiability_of_isometry
-- name    : Besicovitch.rectifiable_of_forcesOneRectifiability_of_isometry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:59.415379+00:00
-- url     : https://prove2.me/theorems/0e40cb42-dd8b-5a2b-8b8f-1e41e55f5f7a
-- title:
--   Besicovitch: rectifiable of forces One Rectifiability of isometry
-- statement:
--   A forcing theorem in an isometric subspace applies to measurable sets contained in its image.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Isometry.lean#L57-L77
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Isometry.lean#L57-L77

module
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Definitions.hex_39.hex_60.Def_Besicovitch_Rectifiability_Isometry
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

theorem Besicovitch.rectifiable_of_forcesOneRectifiability_of_isometry {f : X → Y}
    (hf : Isometry f) {beta : ℝ≥0∞} (hforce : ForcesOneRectifiability X beta)
    {s : Set Y} (hs : MeasurableSet s) (hsrange : s ⊆ range f)
    (hfinite : μH[1] s < ∞)
    (hdensity : ∀ᵐ x ∂μH[1].restrict s, beta ≤ lowerOneDensity s x) :
    IsCountablyOneRectifiable s := by sorry
