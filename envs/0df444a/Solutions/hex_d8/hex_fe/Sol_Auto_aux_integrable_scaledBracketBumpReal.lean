-- Prove2me | solution 1 for Auto.aux_integrable_scaledBracketBumpReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:20:30.509489+00:00
-- url     : https://prove2.me/submissions/f178cf04-44f4-41bc-9a9c-08a31a2d5227

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_fd.hex_da.Thm_Auto_aux_twoBump_baseIntegrable

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (n s : ℝ) (hn : 1 < n) (hs : 0 < s) :
    Integrable (fun x : ℝ => scaledBracketBumpReal n s x) := by
  unfold scaledBracketBumpReal
  change Integrable (fun x : ℝ => s⁻¹ * (1 + |s⁻¹ * x|) ^ (-n))
  have hcomp : Integrable (fun x : ℝ => (1 + |s⁻¹ * x|) ^ (-n)) :=
    (aux_twoBump_baseIntegrable n hn).comp_mul_left' (inv_ne_zero hs.ne')
  exact hcomp.const_mul s⁻¹
end Auto
