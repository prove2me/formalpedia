-- Prove2me | Theorems.hex_35.hex_7c.Thm_IsCadlag_norm
-- name    : IsCadlag.norm
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:21:03.578077+00:00
-- url     : https://prove2.me/theorems/357c76a7-89b4-5095-8c4d-a325a111293b
-- title:
--   Is Cadlag: norm
-- statement:
--   The source theorem `IsCadlag.norm` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Cadlag.lean#L129-L131

import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002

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

theorem IsCadlag.norm {κ F : Type*} [TopologicalSpace κ] [NormedAddCommGroup F] [Preorder κ]
    {f : κ → F} (hf : IsCadlag f) : IsCadlag (fun i ↦ ‖f i‖) := by sorry
