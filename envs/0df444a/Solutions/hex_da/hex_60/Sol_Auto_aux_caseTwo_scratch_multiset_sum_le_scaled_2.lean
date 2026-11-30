-- Prove2me | solution 2 for Auto.aux_caseTwo.scratch_multiset_sum_le_scaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:41:11.489101+00:00
-- url     : https://prove2.me/submissions/686df68e-8035-4b50-8da9-05c126c480b1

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
    (f g : α → ℝ) (D : ℝ) (h : ∀ q ∈ P, f q ≤ D * g q) :
    (P.map f).sum ≤ D * (P.map g).sum := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons a P ih =>
      have hP : ∀ q ∈ P, f q ≤ D * g q := by
        intro q hq
        exact h q (by simp [hq])
      simp only [Multiset.map_cons, Multiset.sum_cons]
      calc
        f a + (P.map f).sum ≤ D * g a + D * (P.map g).sum :=
          add_le_add (h a (by simp)) (ih hP)
        _ = D * (g a + (P.map g).sum) := by ring
end Auto.aux_caseTwo
