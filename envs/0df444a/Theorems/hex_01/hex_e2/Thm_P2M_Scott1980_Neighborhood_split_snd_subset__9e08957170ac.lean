-- Prove2me | Theorems.hex_01.hex_e2.Thm_P2M_Scott1980_Neighborhood_split_snd_subset__9e08957170ac
-- name    : P2M_Scott1980_Neighborhood_split_snd_subset__9e08957170ac
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:26:20.038886+00:00
-- url     : https://prove2.me/theorems/01e2f04d-7258-4f20-8f23-970dce5c9012
-- title:
--   P2 M Scott1980 Neighborhood split snd subset  9e08957170ac: P2 M Scott1980 Neighborhood split snd subset  9e08957170ac
-- statement:
--   **Generalization of `Theorem88.lean`'s `split_snd_subset`**: a splitting operation's second
--   output is a subset of `B` (from `I ∪ J = B`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L304-L308
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L304-L308

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem P2M_Scott1980_Neighborhood_split_snd_subset__9e08957170ac {α γ : Type*} {E : NeighborhoodSystem γ}
    {split : Set α → Set γ → Set α → Set γ × Set γ} (hsplit : SplitSpec' E split)
    {A : Set α} {B : Set γ} (hAB : A = ∅ ↔ B = ∅) (hBE : B = ∅ ∨ E.mem B) (Xn : Set α) :
    (split A B Xn).2 ⊆ B := by sorry

alias «Scott1980».«Neighborhood».«split_snd_subset'» := P2M_Scott1980_Neighborhood_split_snd_subset__9e08957170ac
