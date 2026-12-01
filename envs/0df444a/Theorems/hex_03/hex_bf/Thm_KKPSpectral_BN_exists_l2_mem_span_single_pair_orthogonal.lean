-- Prove2me | Theorems.hex_03.hex_bf.Thm_KKPSpectral_BN_exists_l2_mem_span_single_pair_orthogonal
-- name    : KKPSpectral.BN.exists_l2_mem_span_single_pair_orthogonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:50:16.237556+00:00
-- url     : https://prove2.me/theorems/03bf2aae-221c-5d32-bb96-b87d821d3b22
-- title:
--   BN: exists l2 mem span single pair orthogonal
-- statement:
--   A unit vector in `span {e i, e j}` orthogonal to a top eigenvector.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L161-L224
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Spectral/Interlace.lean#L161-L224

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem KKPSpectral.BN.exists_l2_mem_span_single_pair_orthogonal (hA : A.IsHermitian)
    [Nontrivial n] {i j : n} (hij : i ≠ j) :
    ∃ x : n → ℝ,
      x ∈ Submodule.span ℝ ({Pi.single i (1 : ℝ), Pi.single j 1} : Set (n → ℝ)) ∧
        ∑ k, x k ^ 2 = 1 ∧
        euclInner ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
            ⟨0, Fintype.card_pos⟩)
          (toLp 2 x) = 0 := by sorry

alias «BN».«exists_l2_mem_span_single_pair_orthogonal» := KKPSpectral.BN.exists_l2_mem_span_single_pair_orthogonal
