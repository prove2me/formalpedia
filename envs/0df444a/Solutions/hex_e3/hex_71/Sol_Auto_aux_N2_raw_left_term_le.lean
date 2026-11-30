-- Prove2me | solution 1 for Auto.aux_N2_raw_left_term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:13:11.934247+00:00
-- url     : https://prove2.me/submissions/dc3dee35-fdd3-4108-83d8-831d618d95fe

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_de.hex_47.Thm_Auto_aux_N2_left_term_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    let summand : OrderedFinpartition 2 → ℝ := fun c =>
      C_derivativeEstimateForG c.length *
        (∏ j, C_gaussianBumpDecay (c.partSize j) 4)
    summand ((OrderedFinpartition.extendEquiv 1)
      ⟨OrderedFinpartition.atomic 1, none⟩) ≤ 54 * 3600 * 3600 := by
  let summand : OrderedFinpartition 2 → ℝ := fun c =>
    C_derivativeEstimateForG c.length *
      (∏ j, C_gaussianBumpDecay (c.partSize j) 4)
  change summand ((OrderedFinpartition.extendEquiv 1)
    ⟨OrderedFinpartition.atomic 1, none⟩) ≤ 54 * 3600 * 3600
  have summand_congr {c d : OrderedFinpartition 2} (h : c = d) :
      summand c = summand d := by
    subst d
    rfl
  have heq :
      (OrderedFinpartition.extendEquiv 1)
          ⟨OrderedFinpartition.atomic 1, none⟩ =
        (OrderedFinpartition.atomic 1).extendLeft := by
    rw [OrderedFinpartition.extendEquiv_apply, OrderedFinpartition.extend_none]
  calc
    summand ((OrderedFinpartition.extendEquiv 1)
        ⟨OrderedFinpartition.atomic 1, none⟩) =
      summand ((OrderedFinpartition.atomic 1).extendLeft) := summand_congr heq
    _ ≤ 54 * 3600 * 3600 := by
      dsimp [summand]
      exact aux_N2_left_term_le
end Auto
