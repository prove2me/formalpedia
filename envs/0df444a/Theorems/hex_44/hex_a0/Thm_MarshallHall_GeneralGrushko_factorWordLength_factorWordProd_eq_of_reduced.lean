-- Prove2me | Theorems.hex_44.hex_a0.Thm_MarshallHall_GeneralGrushko_factorWordLength_factorWordProd_eq_of_reduced
-- name    : MarshallHall.GeneralGrushko.factorWordLength_factorWordProd_eq_of_reduced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:07:23.342496+00:00
-- url     : https://prove2.me/theorems/44a071cd-e0d0-5e23-b760-f72e64656c19
-- title:
--   General Grushko: factor Word Length factor Word Prod eq of reduced
-- statement:
--   The General Grushko construction uses the factor Word Length factor Word Prod eq of reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L760-L769
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L760-L769

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.factorWordLength_factorWordProd_eq_of_reduced {u : List (Sum G H)}
    (hne : ∀ a ∈ u, a ≠ Sum.inl 1 ∧ a ≠ Sum.inr 1)
    (hchain : u.IsChain (fun a b =>
      binarySumIndex (G := G) (H := H) a ≠
        binarySumIndex (G := G) (H := H) b)) :
    factorWordLength (factorWordProd u) = u.length := by sorry
