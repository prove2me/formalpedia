-- Prove2me | Theorems.hex_2b.hex_0d.Thm_BN_exists_l2_mem_span_single_pair_orthogonal
-- name    : BN.exists_l2_mem_span_single_pair_orthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:48.599005+00:00
-- url     : https://prove2.me/theorems/2b0d27a6-bce3-4395-9e33-1b89ea5c85d2
-- title:
--   BN: exists l2 mem span single pair orthogonal
-- statement:
--   A unit vector in `span {e i, e j}` orthogonal to a top eigenvector.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L159-L222
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Interlace.lean#L159-L222

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem BN.exists_l2_mem_span_single_pair_orthogonal (hA : A.IsHermitian)
    [Nontrivial n] {i j : n} (hij : i ≠ j) :
    ∃ x : n → ℝ,
      x ∈ Submodule.span ℝ ({Pi.single i (1 : ℝ), Pi.single j 1} : Set (n → ℝ)) ∧
        ∑ k, x k ^ 2 = 1 ∧
        euclInner ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
            ⟨0, Fintype.card_pos⟩)
          (toLp 2 x) = 0 := by sorry
