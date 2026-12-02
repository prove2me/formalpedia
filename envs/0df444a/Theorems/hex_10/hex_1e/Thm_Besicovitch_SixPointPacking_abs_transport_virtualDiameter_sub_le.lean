-- Prove2me | Theorems.hex_10.hex_1e.Thm_Besicovitch_SixPointPacking_abs_transport_virtualDiameter_sub_le
-- name    : Besicovitch.SixPointPacking.abs_transport_virtualDiameter_sub_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:52:06.193015+00:00
-- url     : https://prove2.me/theorems/101e23cd-2ce4-523d-b78a-327005e9f04d
-- title:
--   Six Point Packing: abs transport virtual Diameter sub le
-- statement:
--   Pairwise center errors bound the change in virtual diameter by the same error.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean#L119-L132
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean#L119-L132

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration configuration' : SixPointConfiguration E}

theorem Besicovitch.SixPointPacking.abs_transport_virtualDiameter_sub_le (packing : SixPointPacking configuration)
    (hdistance : ∀ i j : packing.support, i ≠ j → i.1.1 = j.1.1 →
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤
        dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2))
    {eta : ℝ} (hperturb : ∀ i j : packing.support,
      |dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2) -
        dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2)| ≤ eta) :
    |(packing.transport hdistance).virtualDiameter - packing.virtualDiameter| ≤ eta := by sorry
