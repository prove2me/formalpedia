-- Prove2me | solution 1 for Besicovitch.setEDist_toReal_le_dist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:18.95996+00:00
-- url     : https://prove2.me/submissions/b6fa6050-a778-4d59-93c3-ee830f9106f1

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Theorems.hex_28.hex_34.Thm_Besicovitch_setEDist_le_edist_of_mem
public import Theorems.hex_e4.hex_d0.Thm_Besicovitch_setEDist_empty_left
public import Theorems.hex_26.hex_6e.Thm_Besicovitch_setEDist_ne_top
attribute [local simp] Besicovitch.setEDist_empty_left

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}
namespace Besicovitch
theorem _root_.solution {Y : Type*} [PseudoMetricSpace Y] {u v : Set Y}
    (hu : u.Nonempty) (hv : v.Nonempty) {x y : Y} (hx : x ∈ u) (hy : y ∈ v) :
    (setEDist u v).toReal ≤ dist x y := by
  have h := setEDist_le_edist_of_mem hx hy
  have hfinite := setEDist_ne_top hu hv
  rw [← ENNReal.toReal_le_toReal hfinite (edist_ne_top x y)] at h
  simpa [edist_dist] using h
end Besicovitch
