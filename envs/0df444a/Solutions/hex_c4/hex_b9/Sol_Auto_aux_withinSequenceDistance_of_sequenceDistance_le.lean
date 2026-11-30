-- Prove2me | solution 1 for Auto.aux_withinSequenceDistance_of_sequenceDistance_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:19:35.527957+00:00
-- url     : https://prove2.me/submissions/f398ee46-ef44-4ec7-bfea-bf214bddf540

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_93.hex_be.Thm_Auto_aux_spacedSequence_monotone


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {a b : ℤ → ℝ}
    (ha : SpacedSequence a) {r : ℕ}
    (h : SequenceDistance a b ≤ (r : WithTop ℕ)) : WithinSequenceDistance a b r := by
  classical
  by_cases hexists : ∃ k : ℕ, WithinSequenceDistance a b k
  · have hdistance : SequenceDistance a b = (Nat.find hexists : WithTop ℕ) := by
      simp [SequenceDistance, hexists]
    have hfind : Nat.find hexists ≤ r := by
      apply WithTop.coe_le_coe.mp
      simpa [hdistance] using h
    intro j
    constructor
    · calc
        a (j - r) ≤ a (j - Nat.find hexists) :=
          aux_spacedSequence_monotone ha (by omega)
        _ ≤ b j := (Nat.find_spec hexists j).1
    · calc
        b j ≤ a (j + Nat.find hexists) := (Nat.find_spec hexists j).2
        _ ≤ a (j + r) := aux_spacedSequence_monotone ha (by omega)
  · simp [SequenceDistance, hexists] at h
end Auto
