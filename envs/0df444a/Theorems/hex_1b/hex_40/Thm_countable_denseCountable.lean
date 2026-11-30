-- Prove2me | Theorems.hex_1b.hex_40.Thm_countable_denseCountable
-- name    : countable_denseCountable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:31:00.386955+00:00
-- url     : https://prove2.me/theorems/1b40e900-e7c1-5fe8-8596-eadf9adf68b6
-- title:
--   countable dense Countable
-- statement:
--   The source theorem `countable_denseCountable` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/DenseCountable.lean#L26-L28

import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# A dense countable subset of a second-countable topological space

-/

theorem countable_denseCountable {T : Type*} [TopologicalSpace T] [SecondCountableTopology T] :
    (denseCountable T).Countable := by sorry
