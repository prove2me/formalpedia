-- Prove2me | Theorems.hex_2f.hex_27.Thm_Besicovitch_SixPointPacking_transport_virtualDiameter_le_add
-- name    : Besicovitch.SixPointPacking.transport_virtualDiameter_le_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:52:00.72144+00:00
-- url     : https://prove2.me/theorems/2f27ab83-ff05-5042-b13d-37c8c97750bc
-- title:
--   Six Point Packing: transport virtual Diameter le add
-- statement:
--   An upper perturbation of all supported distances bounds the transported virtual diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean#L66-L89
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Score.lean#L66-L89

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

theorem Besicovitch.SixPointPacking.transport_virtualDiameter_le_add (packing : SixPointPacking configuration)
    (hdistance : ∀ i j : packing.support, i ≠ j → i.1.1 = j.1.1 →
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤
        dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2))
    {eta : ℝ} (hperturb : ∀ i j : packing.support,
      dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2) ≤
        dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) + eta) :
    (packing.transport hdistance).virtualDiameter ≤ packing.virtualDiameter + eta := by sorry
