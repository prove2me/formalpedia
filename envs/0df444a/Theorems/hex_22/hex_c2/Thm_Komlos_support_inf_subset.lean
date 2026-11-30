-- Prove2me | Theorems.hex_22.hex_c2.Thm_Komlos_support_inf_subset
-- name    : Komlos.support_inf_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:37:09.222259+00:00
-- url     : https://prove2.me/theorems/22c24b44-f530-45df-8656-a74c036eaa43
-- title:
--   Komlos: support inf subset
-- statement:
--   The Komlos construction uses the support inf subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L67-L73
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L67-L73

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.support_inf_subset {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s)
    (hQ : Q.support ⊆ s) : (P ⊓ Q).support ⊆ s := by sorry
