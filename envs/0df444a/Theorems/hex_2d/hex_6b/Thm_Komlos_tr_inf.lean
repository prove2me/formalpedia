-- Prove2me | Theorems.hex_2d.hex_6b.Thm_Komlos_tr_inf
-- name    : Komlos.tr_inf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:06:37.31678+00:00
-- url     : https://prove2.me/theorems/2d6ba22e-edcc-45db-87eb-518c123adb00
-- title:
--   Komlos: tr inf
-- statement:
--   The Komlos construction uses the tr inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Translation.lean#L43-L45
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Translation.lean#L43-L45

module
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*} [AddCommGroup E]

theorem Komlos.tr_inf (u : E) (P Q : E →₀ ℝ) : tr u P ⊓ tr u Q = tr u (P ⊓ Q) := by sorry
