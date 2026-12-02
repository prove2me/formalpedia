-- Prove2me | solution 1 for Besicovitch.endpointLambda_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:24:56.276871+00:00
-- url     : https://prove2.me/submissions/d2864c31-e8ed-4ecb-8e8e-e35d17afe77e

module
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Definitions.hex_e3.hex_6b.Def_Besicovitch_SixPoint_EndpointWeights
public import Theorems.hex_8d.hex_00.Thm_Besicovitch_endpointLambda_mem_interval

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution : 0 < endpointLambda := by
  linarith [endpointLambda_mem_interval.1]
end Besicovitch
