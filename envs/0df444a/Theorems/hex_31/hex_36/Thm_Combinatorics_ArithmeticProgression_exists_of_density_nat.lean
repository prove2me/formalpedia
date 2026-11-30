-- Prove2me | Theorems.hex_31.hex_36.Thm_Combinatorics_ArithmeticProgression_exists_of_density_nat
-- name    : Combinatorics.ArithmeticProgression.exists_of_density_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:57:07.004307+00:00
-- url     : https://prove2.me/theorems/3136bffd-b879-5888-b21b-621490806541
-- title:
--   Arithmetic Progression: exists of density nat
-- statement:
--   The Arithmetic Progression construction uses the exists of density nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Szemeredi.lean#L159-L218
-- source:
--   https://github.com/gdahia/DensityHalesJewett/blob/1285e649d0256a848d4693377dd1244065ac49ff/DensityHalesJewett/Szemeredi.lean#L159-L218

module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Definitions.hex_ae.hex_0b.Def_DensityHalesJewett_Main
public import Definitions.hex_f2.hex_65.Def_DensityHalesJewett_Szemeredi
set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open Combinatorics Combinatorics.ArithmeticProgression

theorem Combinatorics.ArithmeticProgression.exists_of_density_nat (k : ℕ) (hk : 3 ≤ k) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (hn : densityTheoremBound k δ ≤ n) (A : Finset ℕ)
    (hAn : A ⊆ range n) (hAδ : δ * n ≤ #A) :
    ∃ P : ArithmeticProgression ℕ k, P.IsSubset (A : Set ℕ) := by sorry
