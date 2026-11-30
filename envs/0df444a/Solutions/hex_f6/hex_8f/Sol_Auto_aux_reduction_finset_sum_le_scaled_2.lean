-- Prove2me | solution 2 for Auto.aux_reduction_finset_sum_le_scaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:26:31.134474+00:00
-- url     : https://prove2.me/submissions/d6e6efca-3efe-4577-8ffb-5aad1c4224c1

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {α : Type*} (Q : Finset α)
    (f g : α → ℝ) (C : ℝ)
    (h : ∀ q ∈ Q, f q ≤ C * g q) :
    (∑ q ∈ Q, f q) ≤ C * ∑ q ∈ Q, g q := by
  classical
  calc
    (∑ q ∈ Q, f q) ≤ ∑ q ∈ Q, C * g q :=
      Finset.sum_le_sum (fun q hq => h q hq)
    _ = C * ∑ q ∈ Q, g q := (Finset.mul_sum Q g C).symm
end Auto
