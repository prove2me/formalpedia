-- Prove2me | Theorems.hex_45.hex_ee.Thm_KKPSpectral_BN_inner_adjMatrix_self
-- name    : KKPSpectral.BN.inner_adjMatrix_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:48:57.328162+00:00
-- url     : https://prove2.me/theorems/45ee6a39-5b26-538d-aa74-a8ddebe905e8
-- title:
--   BN: inner adj Matrix self
-- statement:
--   The Frobenius mass of the adjacency matrix is twice the number of edges.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L98-L102
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L98-L102

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem KKPSpectral.BN.inner_adjMatrix_self :
    inner (G.adjMatrix ℝ) (G.adjMatrix ℝ) = 2 * (G.edgeFinset.card : ℝ) := by sorry

alias «BN».«inner_adjMatrix_self» := KKPSpectral.BN.inner_adjMatrix_self
