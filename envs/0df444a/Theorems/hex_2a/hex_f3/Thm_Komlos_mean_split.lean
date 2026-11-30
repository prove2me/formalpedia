-- Prove2me | Theorems.hex_2a.hex_f3.Thm_Komlos_mean_split
-- name    : Komlos.mean_split
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:56:19.070804+00:00
-- url     : https://prove2.me/theorems/2af31ad1-c533-5c2e-b292-f925939beb98
-- title:
--   Komlos: mean split
-- statement:
--   The Komlos construction uses the mean split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L142-L149
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Split.lean#L142-L149

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
variable [AddCommGroup E] [Module ℝ E]

theorem Komlos.mean_split (v : E) (P : E →₀ ℝ) : mean (split v P) = (mean P, splitBit v P) := by sorry
