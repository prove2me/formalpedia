-- Prove2me | Theorems.hex_46.hex_09.Thm_SYK_CLT_Rademacher_subgaussian
-- name    : SYK.CLT.Rademacher.subgaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:45.103137+00:00
-- url     : https://prove2.me/theorems/4609ca8e-1aa9-5ac5-a2aa-adb2a59d6bfc
-- title:
--   Rademacher: subgaussian
-- statement:
--   The Rademacher construction uses the subgaussian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean#L355-L401
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean#L355-L401

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SYK.GaussianChaos
open SYK SYK.CLT SYK.CLT.Rademacher

theorem SYK.CLT.Rademacher.subgaussian (N : ℕ) (hN : 1 ≤ N) :
    radE N (fun ε => exp (sgnSum N ε ^ 2 / (4 * N))) ≤
      2 * exp 1 / (1 - exp (-1 / 2)) := by sorry
