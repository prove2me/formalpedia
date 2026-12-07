-- Prove2me | Theorems.hex_43.hex_49.Thm_Kyprianou_Ch10_Bridges_originalConditioningHasNoGlobalAliveLaw
-- name    : Kyprianou.Ch10.Bridges.originalConditioningHasNoGlobalAliveLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T09:46:07.308429+00:00
-- url     : https://prove2.me/theorems/4349966a-ab4e-5e7e-a775-2411b673bd49
-- title:
--   Counterexample to a single subcritical alive law in the original Chapter 10 statement
-- statement:
--   For the deterministic Lévy driver X(t)=x−t, a putative single tilted measure gives mass one-half to the whole space at time one from x=2, but gives the same set mass zero at time three.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Topology.Instances.EReal.Lemmas

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning

theorem Kyprianou.Ch10.Bridges.originalConditioningHasNoGlobalAliveLaw : ¬ Kyprianou.Ch10.StageD1Certificates.certTheorem10_10 := by sorry
