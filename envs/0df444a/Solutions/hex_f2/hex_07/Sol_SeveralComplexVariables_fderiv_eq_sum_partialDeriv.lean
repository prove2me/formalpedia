-- Prove2me | solution 1 for SeveralComplexVariables.fderiv_eq_sum_partialDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:52.061708+00:00
-- url     : https://prove2.me/submissions/9010905c-36d5-41b0-8768-8f8dbdb854b1

module
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_ec.hex_32.Def_SeveralComplexVariables_Basic
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function Set
open scoped Classical Topology
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
namespace SeveralComplexVariables
theorem _root_.solution {f : (ι → ℂ) → F} {z : ι → ℂ}
    (hf : DifferentiableAt ℂ f z) (v : ι → ℂ) :
    fderiv ℂ f z v = ∑ i, v i • partialDeriv i f z := by
  simp_rw [partialDeriv_eq_fderiv hf, ← map_smul, ← map_sum]
  congr 1
  ext j
  simp [Pi.single_apply]
end SeveralComplexVariables
