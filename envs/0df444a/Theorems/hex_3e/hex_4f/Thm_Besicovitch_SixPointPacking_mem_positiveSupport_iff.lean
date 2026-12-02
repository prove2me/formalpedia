-- Prove2me | Theorems.hex_3e.hex_4f.Thm_Besicovitch_SixPointPacking_mem_positiveSupport_iff
-- name    : Besicovitch.SixPointPacking.mem_positiveSupport_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:53:15.108449+00:00
-- url     : https://prove2.me/theorems/3e4f31ad-9df2-5b40-9aea-8297a3ea9e26
-- title:
--   Six Point Packing: mem positive Support iff
-- statement:
--   Membership in the positive support is exactly positivity of the corresponding radius.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FiniteProperty.lean#L45-L52
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/FiniteProperty.lean#L45-L52

module
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Definitions.hex_35.hex_f4.Def_Besicovitch_SixPoint_FiniteProperty
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E} (packing : SixPointPacking configuration)

theorem Besicovitch.SixPointPacking.mem_positiveSupport_iff {index : SixPointIndex} :
    index ∈ packing.positiveSupport ↔
      ∃ hindex : index ∈ packing.support, 0 < (packing.radius ⟨index, hindex⟩ : ℝ) := by sorry
