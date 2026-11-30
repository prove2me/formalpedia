-- Prove2me | Theorems.hex_3a.hex_43.Thm_DensityHalesJewett_Subspace_wordMap_consLine
-- name    : DensityHalesJewett.Subspace.wordMap_consLine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:22.660055+00:00
-- url     : https://prove2.me/theorems/3a43ae64-7da5-4710-8a91-de8391b63312
-- title:
--   Subspace: word Map cons Line
-- statement:
--   The Subspace construction uses the word Map cons Line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Canonization.lean#L87-L94
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Canonization.lean#L87-L94

module
public import Definitions.hex_95.hex_21.Def_DensityHalesJewett_Subspace
public import Mathlib.Data.Finite.Prod
public import Mathlib.Data.Finite.Sum
public import Definitions.hex_66.hex_ac.Def_DensityHalesJewett_Canonization
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.Subspace
variable {α η θ ι : Type*}

theorem DensityHalesJewett.Subspace.wordMap_consLine {ℓ : ℕ} {B B' : Type*} (V : Combinatorics.Subspace (Fin ℓ) α B)
    (l : Combinatorics.Line α B') (x : Fin (ℓ + 1) → Option α) :
    wordMap (consLine V l) x
      = Sum.elim (wordMap V fun i ↦ x i.succ) (Line.fillOption l (x 0)) := by sorry
