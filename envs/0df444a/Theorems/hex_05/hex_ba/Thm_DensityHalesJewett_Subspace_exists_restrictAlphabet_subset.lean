-- Prove2me | Theorems.hex_05.hex_ba.Thm_DensityHalesJewett_Subspace_exists_restrictAlphabet_subset
-- name    : DensityHalesJewett.Subspace.exists_restrictAlphabet_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:53.737411+00:00
-- url     : https://prove2.me/theorems/05ba76e7-0fc8-5049-9be5-3966d75aaed1
-- title:
--   Subspace: exists restrict Alphabet subset
-- statement:
--   A dense family over `Fin (k+1)` contains the `Fin k` restriction of a subspace.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/UniformFibers.lean#L721-L728
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/UniformFibers.lean#L721-L728

module
public import Definitions.hex_3f.hex_1a.Def_DensityHalesJewett_GrahamRothschild
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Linarith
public import Definitions.hex_b5.hex_da.Def_DensityHalesJewett_UniformFibers
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open scoped BigOperators
open DensityHalesJewett
open DensityHalesJewett.Subspace

theorem DensityHalesJewett.Subspace.exists_restrictAlphabet_subset {k : ℕ} (hDHJ : HasDensityHJ k)
    (m : ℕ) (hm : 1 ≤ m) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : restrictAlphabetBound k m δ ≤ n)
    (A : Finset (Fin n → Fin (k + 1)))
    (hA : δ * (k + 1 : ℝ) ^ n ≤ #A) :
    ∃ V : Combinatorics.Subspace (Fin m) (Fin (k + 1)) (Fin n),
      restrictAlphabet V Fin.castSuccEmb ⊆ A := by sorry
