-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_positiveGammaPower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:13.962187+00:00
-- url     : https://prove2.me/submissions/767db6a0-1145-4e74-9fca-5b91f0d24cc1

module
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_94.hex_a5.Def_Pochhammer_ComplexPowMeasurable
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Definitions.hex_a8.hex_39.Def_Pochhammer_PositiveCpow
public import Theorems.hex_20.hex_b2.Thm_DirichletTransform_hasDerivAt_positiveCpow

set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
namespace DirichletTransform
theorem _root_.solution {a : ℂ} (ha : 2 < a.re) (x : ℝ) :
    HasDerivAt (positiveGammaPower a) (positiveGammaPower (a - 1) x) x := by
  have ham : 0 < (a - 1).re := by simp only [sub_re, one_re]; linarith
  have ham0 : a - 1 ≠ 0 := by intro h; simp [h] at ham
  have hg : Gamma a = (a - 1) * Gamma (a - 1) := by
    simpa using Gamma_add_one (a - 1) ham0
  convert! (hasDerivAt_positiveCpow (a := a - 1)
    (by simp only [sub_re, one_re]; linarith) x).div_const (Gamma a) using 1
  change positiveCpow (a - 1 - 1) x / Gamma (a - 1) = _
  rw [hg]
  field_simp [ham0]
end DirichletTransform
