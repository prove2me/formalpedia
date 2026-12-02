-- Prove2me | Theorems.hex_17.hex_5b.Thm_Besicovitch_isCompact_compactAttachmentUnion
-- name    : Besicovitch.isCompact_compactAttachmentUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:08:08.188774+00:00
-- url     : https://prove2.me/theorems/175b7d79-7710-5771-95f9-2b185ad31689
-- title:
--   Besicovitch: is Compact compact Attachment Union
-- statement:
--   Finite total hole diameter makes the full attachment union compact.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/CompactAttachmentUnion.lean#L35-L113
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/CompactAttachmentUnion.lean#L35-L113

module
public import Definitions.hex_2b.hex_7a.Def_Besicovitch_Rectifiability_ConvexAttachment
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Definitions.hex_b1.hex_a8.Def_Besicovitch_Rectifiability_CompactAttachmentUnion
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open scoped ENNReal Topology
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Besicovitch.isCompact_compactAttachmentUnion [CompleteSpace E] [Nontrivial E] [MeasurableSpace E]
    {mu : MeasureTheory.Measure E}
    {F : Set E} (hF : IsCompact F)
    {alpha : ℝ} (halpha : 0 < alpha) {chosen : Set (Set E)}
    (hchosen : chosen ⊆ badConvexSets mu F alpha)
    (hsum : ∑' V : chosen, Metric.ediam (V : Set E) ≠ ∞) :
    IsCompact (compactAttachmentUnion F chosen) := by sorry
