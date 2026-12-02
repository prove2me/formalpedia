-- Prove2me | solution 1 for Besicovitch.one_lt_endpoint_weight_penalty_margin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:24:55.723063+00:00
-- url     : https://prove2.me/submissions/6d68ad05-af05-44a8-b092-ca2717ece52d

module
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Definitions.hex_e3.hex_6b.Def_Besicovitch_SixPoint_EndpointWeights
public import Theorems.hex_8d.hex_00.Thm_Besicovitch_endpointLambda_mem_interval
public import Theorems.hex_ff.hex_54.Thm_Besicovitch_endpointMu_mem_interval
public import Theorems.hex_85.hex_5b.Thm_Besicovitch_cStar_mem_isolation_box


set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    1 < weightedSecondPenalty cStar endpointLambda endpointMu - (2 + endpointMu) := by
  have hc := cStar_mem_isolation_box.1
  have hlambda := endpointLambda_mem_interval.1
  have hmu := endpointMu_mem_interval.1
  rw [weightedSecondPenalty]
  nlinarith
end Besicovitch
