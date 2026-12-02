-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.phase_cos_ne_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:27:34.182154+00:00
-- url     : https://prove2.me/submissions/12530bd7-0d57-433c-a405-437fdee39ead

module
public import Definitions.hex_35.hex_68.Def_UnitaryProducts_PaperProof_SpinRemainders
public import Definitions.hex_2f.hex_d3.Def_UnitaryProducts_PaperProof_SpinUniform

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter Asymptotics Complex Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof UnitaryProducts.PaperProof.Spin
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution {ω : ℝ} (hω : 0 < ω) (hω2 : ω < 2 * π) :
    Real.cos (ω / 2) ≠ -1 ∧ Real.cos (ω / 2) ≠ 1 := by
  have hs : Real.sin (ω / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < ω / 2) (by linarith)).ne'
  have htrig := Real.cos_sq_add_sin_sq (ω / 2)
  constructor
  · intro h
    rw [h] at htrig
    apply hs
    apply sq_eq_zero_iff.mp
    linarith
  · intro h
    rw [h] at htrig
    apply hs
    apply sq_eq_zero_iff.mp
    linarith
end UnitaryProducts.PaperProof.Spin
