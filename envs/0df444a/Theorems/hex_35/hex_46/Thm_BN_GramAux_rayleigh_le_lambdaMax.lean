-- Prove2me | Theorems.hex_35.hex_46.Thm_BN_GramAux_rayleigh_le_lambdaMax
-- name    : BN.GramAux.rayleigh_le_lambdaMax
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:55:04.189186+00:00
-- url     : https://prove2.me/theorems/35465e51-1106-58b4-bfd8-a37e4a672440
-- title:
--   Gram Aux: rayleigh le lambda Max
-- statement:
--   The Gram Aux construction uses the rayleigh le lambda Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L112-L122
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Gram.lean#L112-L122

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
open BN.GramAux
open Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.GramAux.rayleigh_le_lambdaMax [Nonempty n] (hB : B.IsHermitian) {u : n → ℝ}
    (hu : u ⬝ᵥ u = 1) :
    u ⬝ᵥ B *ᵥ u ≤ lambdaMax hB := by sorry
