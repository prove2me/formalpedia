-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.HasDeg.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:27:39.134972+00:00
-- url     : https://prove2.me/submissions/c83c5194-8be9-4147-87c2-2809cafb9823

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Theorems.hex_a2.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_of_generators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
attribute [instance] FibreCurve.fk FibreCurve.fκ FibreCurve.alg
open GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
open ProjectiveLinePlaces
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ϖ : Ω} (Γ : FibreCurve ξ ϖ) {L L' M : Lat ξ Ω} {d d' : ℤ}
variable {Γ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
namespace HasDeg
theorem _root_.solution (hξ : IsCptGen ξ) (h : Γ.HasDeg L d) (h' : Γ.HasDeg L d') : d = d' := by
  obtain ⟨e, f, r, he, hf, hr, -, hd⟩ := h'
  exact (h.of_generators hξ e f r he hf fun i => (hr i).2).2.2.symm.trans hd
end HasDeg
end GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
