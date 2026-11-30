-- Prove2me | Theorems.hex_06.hex_03.Thm_DensityHalesJewett_Subspace_wordMap_compose
-- name    : DensityHalesJewett.Subspace.wordMap_compose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:19.085002+00:00
-- url     : https://prove2.me/theorems/0603ff26-ca5e-4f6e-95c5-eaaaeddd8a0d
-- title:
--   Subspace: word Map compose
-- statement:
--   The Subspace construction uses the word Map compose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Canonization.lean#L63-L66
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Canonization.lean#L63-L66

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

theorem DensityHalesJewett.Subspace.wordMap_compose (V : Combinatorics.Subspace η α ι) (W : Combinatorics.Subspace θ α η)
    (x : θ → Option α) : wordMap (compose V W) x = wordMap V (wordMap W x) := by sorry
