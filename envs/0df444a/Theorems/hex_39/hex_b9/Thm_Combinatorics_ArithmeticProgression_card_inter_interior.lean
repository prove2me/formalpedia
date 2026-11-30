-- Prove2me | Theorems.hex_39.hex_b9.Thm_Combinatorics_ArithmeticProgression_card_inter_interior
-- name    : Combinatorics.ArithmeticProgression.card_inter_interior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:02:49.659023+00:00
-- url     : https://prove2.me/theorems/39b97026-ca22-5586-aff8-1fde558c984c
-- title:
--   Arithmetic Progression: card inter interior
-- statement:
--   The Arithmetic Progression construction uses the card inter interior property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L140-L155
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L140-L155

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression

theorem Combinatorics.ArithmeticProgression.card_inter_interior (n W : ℕ) (A : Finset ℕ) (hAn : A ⊆ range n) :
    #A ≤ #(A ∩ Icc W (n - W)) + 2 * W := by sorry
