-- Prove2me | Theorems.hex_39.hex_bf.Thm_Besicovitch_sigmaOne_le_barS_of_sixPointFiniteProperty
-- name    : Besicovitch.sigmaOne_le_barS_of_sixPointFiniteProperty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:55:06.451168+00:00
-- url     : https://prove2.me/theorems/39bf119b-9c6b-540d-bcfe-d53fdfbc1e64
-- title:
--   Besicovitch: sigma One le bar S of six Point Finite Property
-- statement:
--   The desired bound follows from the finite six-point property at the certified endpoint.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Main/Bound.lean#L68-L71
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Main/Bound.lean#L68-L71

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_c7.hex_2c.Def_Besicovitch_BPC_Rectifiability
public import Definitions.hex_d9.hex_2f.Def_Besicovitch_BPC_SixPointTransfer
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_92.hex_bb.Def_Besicovitch_Main_Bound
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem Besicovitch.sigmaOne_le_barS_of_sixPointFiniteProperty
    (hfinite : SixPointFiniteProperty E barS) :
    sigmaOne E ≤ barS := by sorry
