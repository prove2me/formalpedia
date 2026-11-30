-- Prove2me | solution 1 for Auto.aux_multiplierIndex_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:28:42.449725+00:00
-- url     : https://prove2.me/submissions/d01b7eef-500b-4f93-b93b-68dd5e03208d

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
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) :
    (0 < ι.1.1 ∧ ι.1.2 = 0) ∨ (ι.1.1 < 0 ∧ ι.1.2 = 0) ∨
      (ι.1.1 = 0 ∧ ι.1.2.natAbs ≤ geometricDelta γ) := by
  rcases ι.property with hhorizontal | hvertical
  · rcases hhorizontal with ⟨hne, hsecond⟩
    rcases lt_trichotomy ι.1.1 0 with hneg | hzero | hpos
    · exact Or.inr (Or.inl ⟨hneg, hsecond⟩)
    · exact False.elim (hne hzero)
    · exact Or.inl ⟨hpos, hsecond⟩
  · exact Or.inr (Or.inr hvertical)
end Auto
