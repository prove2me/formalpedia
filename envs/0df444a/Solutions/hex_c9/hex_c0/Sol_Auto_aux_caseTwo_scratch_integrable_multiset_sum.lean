-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_integrable_multiset_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:06:43.826485+00:00
-- url     : https://prove2.me/submissions/dc644fc1-38d0-4a65-a06b-b39d5544a36b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution {α : Type*} (P : Multiset α)
    (g : α → ℝ → ℝ) (hg : ∀ q ∈ P, Integrable (g q)) :
    Integrable (fun x : ℝ => (P.map fun q => g q x).sum) := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      apply Integrable.add
      · exact hg a (by simp)
      · apply ih
        intro q hq
        exact hg q (by simp [hq])
end Auto.aux_caseTwo
