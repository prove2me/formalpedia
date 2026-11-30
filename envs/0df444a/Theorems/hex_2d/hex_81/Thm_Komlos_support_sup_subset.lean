-- Prove2me | Theorems.hex_2d.hex_81.Thm_Komlos_support_sup_subset
-- name    : Komlos.support_sup_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:43:38.514814+00:00
-- url     : https://prove2.me/theorems/2d81d4ba-722d-40ad-83f7-2cd5772f1ea9
-- title:
--   Komlos: support sup subset
-- statement:
--   The Komlos construction uses the support sup subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L75-L81
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Distribution.lean#L75-L81

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}

theorem Komlos.support_sup_subset {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s)
    (hQ : Q.support ⊆ s) : (P ⊔ Q).support ⊆ s := by sorry
