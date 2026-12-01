-- Prove2me | Theorems.hex_24.hex_19.Thm_KKPSpectral_BN_trace_adjMatrix_mul_self
-- name    : KKPSpectral.BN.trace_adjMatrix_mul_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:48:28.754385+00:00
-- url     : https://prove2.me/theorems/2419eb97-79a9-500d-a50c-0c714777e3eb
-- title:
--   BN: trace adj Matrix mul self
-- statement:
--   The diagonal of `A_G²` records vertex degrees.
--
--   Source: https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L93-L95
-- source:
--   https://github.com/shaikidris/kkp-connected-spectral-counterexamples/blob/c611a4a733fe796809cd941f96ff8f2c294fd1ef/BN/Basic/Spectrum.lean#L93-L95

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

theorem KKPSpectral.BN.trace_adjMatrix_mul_self :
    (G.adjMatrix ℝ * G.adjMatrix ℝ).trace = ∑ v, (G.degree v : ℝ) := by sorry

alias «BN».«trace_adjMatrix_mul_self» := KKPSpectral.BN.trace_adjMatrix_mul_self
