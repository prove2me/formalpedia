-- Prove2me | Theorems.hex_1e.hex_d2.Thm_Komlos_mean_tr
-- name    : Komlos.mean_tr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:06:49.261806+00:00
-- url     : https://prove2.me/theorems/1ed2449f-e27c-4c98-99db-7154361f259f
-- title:
--   Komlos: mean tr
-- statement:
--   The Komlos construction uses the mean tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Translation.lean#L54-L57
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Translation.lean#L54-L57

module
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*} [AddCommGroup E]

theorem Komlos.mean_tr [Module ℝ E] (u : E) (P : E →₀ ℝ) :
    mean (tr u P) = mean P + mass P • u := by sorry
