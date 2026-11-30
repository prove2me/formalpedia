-- Prove2me | Theorems.hex_35.hex_d6.Thm_Combinatorics_ArithmeticProgression_denseGrids_card_lower_bound
-- name    : Combinatorics.ArithmeticProgression.denseGrids_card_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:03:08.067153+00:00
-- url     : https://prove2.me/theorems/35d69a60-9960-5929-815e-d5489b1f4366
-- title:
--   Arithmetic Progression: dense Grids card lower bound
-- statement:
--   The Arithmetic Progression construction uses the dense Grids card lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L157-L178
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Varnavides.lean#L157-L178

module
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
public import Definitions.hex_c0.hex_3f.Def_DensityHalesJewett_Varnavides
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics Combinatorics.ArithmeticProgression

theorem Combinatorics.ArithmeticProgression.denseGrids_card_lower_bound (δ : ℝ) (hδ : 0 < δ) (m n D W : ℕ)
    (hm : 0 < m) (hW : m * D ≤ W) (hWsmall : 8 * W ≤ δ * n)
    (A : Finset ℕ) (hAn : A ⊆ range n) (hA : δ * n ≤ #A) :
    δ / 4 * n * D ≤ #(denseGrids (δ / 2) m n D A) := by sorry
