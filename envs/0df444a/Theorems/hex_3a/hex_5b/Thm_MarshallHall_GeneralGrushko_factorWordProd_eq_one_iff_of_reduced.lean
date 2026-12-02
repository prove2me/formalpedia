-- Prove2me | Theorems.hex_3a.hex_5b.Thm_MarshallHall_GeneralGrushko_factorWordProd_eq_one_iff_of_reduced
-- name    : MarshallHall.GeneralGrushko.factorWordProd_eq_one_iff_of_reduced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:12:23.030601+00:00
-- url     : https://prove2.me/theorems/3a5b5efd-e462-5c4b-92aa-56e4a8d51946
-- title:
--   General Grushko: factor Word Prod eq one iff of reduced
-- statement:
--   The General Grushko construction uses the factor Word Prod eq one iff of reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L788-L799
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoReduction.lean#L788-L799

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.factorWordProd_eq_one_iff_of_reduced {u : List (Sum G H)}
    (hne : ∀ a ∈ u, a ≠ Sum.inl 1 ∧ a ≠ Sum.inr 1)
    (hchain : u.IsChain (fun a b =>
      binarySumIndex (G := G) (H := H) a ≠
        binarySumIndex (G := G) (H := H) b)) :
    factorWordProd u = 1 ↔ u = [] := by sorry
