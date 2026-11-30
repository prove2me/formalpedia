-- Prove2me | solution 1 for Auto.aux_standardBump_abs_le_highMajorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:03:39.748583+00:00
-- url     : https://prove2.me/submissions/f89355a9-deed-44f3-8f69-2082ee1f46a4

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_ed.hex_e5.Thm_Auto_aux_standardBumpFinite_tendsto
public import Theorems.hex_55.hex_94.Thm_Auto_aux_standardBumpFinite_add_abs_le_highMajorant

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (r : ℕ) (x : ℝ) :
    |standardBump x| ≤
      3 * (2 : ℝ) ^ (r * (r - 1) / 2 + 2 * r) * (1 + |x|)⁻¹ ^ (r + 1) := by
  have hlim := (Filter.tendsto_add_atTop_iff_nat r).2
    (aux_standardBumpFinite_tendsto x)
  have habs : Tendsto (fun l : ℕ => |standardBumpFinite (r + l) x|)
      atTop (nhds |standardBump x|) := by
    simpa only [Real.norm_eq_abs, add_comm] using hlim.norm
  exact le_of_tendsto' habs (fun l => aux_standardBumpFinite_add_abs_le_highMajorant r l x)
end Auto
