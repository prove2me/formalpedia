-- Prove2me | solution 1 for UnitaryProducts.Paper.corrector_entry_exp_cot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:56.484323+00:00
-- url     : https://prove2.me/submissions/82e003dd-bca5-42c9-a2d3-5ced7d3f5974

module
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions

set_option autoImplicit true
@[expose] public section
public section
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution {x : ℝ} (hs : Real.sin (x / 2) ≠ 0) :
    Complex.exp (-(I * (x : ℂ) / 2)) =
      (Real.sin (x / 2) : ℂ) * ((Real.cot (x / 2) : ℂ) - I) ∧
    Complex.exp (I * (x : ℂ) / 2) =
      (Real.sin (x / 2) : ℂ) * ((Real.cot (x / 2) : ℂ) + I) := by
  have hsC : Complex.sin (x / 2) ≠ 0 := by exact_mod_cast hs
  rw [show -(I * (x : ℂ) / 2) = -((x : ℂ) / 2) * I by ring,
    show I * (x : ℂ) / 2 = ((x : ℂ) / 2) * I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    Real.cot_eq_cos_div_sin]
  push_cast
  constructor
  · field_simp [hsC]
    ring
  · field_simp [hsC]
end UnitaryProducts.Paper
