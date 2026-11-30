-- Prove2me | Theorems.hex_45.hex_cf.Thm_PaperI_Sanity_empty_hcl
-- name    : PaperI.Sanity.empty_hcl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:06:45.16706+00:00
-- url     : https://prove2.me/theorems/45cfde68-71c1-4958-bd0c-8bbb34d602ab
-- title:
--   Sanity: empty hcl
-- statement:
--   The Sanity construction uses the empty hcl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L173-L174
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L173-L174

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.empty_hcl : ∀ i j : Fin 0, i ≠ j →
    (⊥ : SimpleGraph (Fin 2)).Adj (eEmpty (Sum.inl i)) (eEmpty (Sum.inl j)) := by sorry
