-- Prove2me | solution 1 for IsCadlag.norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:48:35.345968+00:00
-- url     : https://prove2.me/submissions/53631828-54f1-4519-be4b-e3f43bb1627f

import Definitions.hex_12.hex_47.Def_SourceProof_af4d4459ff20828cb4b807a3
import Definitions.hex_17.hex_66.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F001
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # cadlag functions

-/


open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

variable {ι E : Type*} [TopologicalSpace ι]

section Jump

end Jump

theorem solution {κ F : Type*} [TopologicalSpace κ] [NormedAddCommGroup F] [Preorder κ]
    {f : κ → F} (hf : IsCadlag f) : IsCadlag (fun i ↦ ‖f i‖ ^ 2) := by
  first
  | exact Prove2MeSourceProof.h_af4d4459ff20828cb4b807a3
  | apply Prove2MeSourceProof.h_af4d4459ff20828cb4b807a3 <;> assumption
