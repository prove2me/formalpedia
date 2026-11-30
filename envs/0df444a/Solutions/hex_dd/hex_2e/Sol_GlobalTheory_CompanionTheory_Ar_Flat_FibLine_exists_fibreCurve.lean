-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FibLine.exists_fibreCurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:03:34.13661+00:00
-- url     : https://prove2.me/submissions/08fffc6c-c34c-4471-a888-326962949f5a

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Theorems.hex_89.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_hasDeg_zero_of_isClosed
import Theorems.hex_a2.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibLine_exists_line_curve_int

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
open GlobalTheory.CompanionTheory.Ar.Flat.FibLine
open ProjectiveLinePlaces Crv.Inhab
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompanionTheory.Ar.Flat.FibLine
theorem _root_.solution : ∃ (X : Scheme.{0}) (Ω : Type) (_ : Field Ω) (ξ : Spec (CommRingCat.of Ω) ⟶ X) (ϖ : Ω)
    (Γ : FibreCurve ξ ϖ), IsCptGen ξ ∧ ϖ ≠ 0 ∧ ¬ IsClosed ({centre Γ.η} : Set X) := by
  obtain ⟨ξ, hξ, Γ, hΓ⟩ := exists_line_curve_int 2
  refine ⟨_, _, _, ξ, _, Γ, hξ, ?_, fun hc => ?_⟩
  · haveI : CharZero (FractionRing (MvPolynomial (Fin 1) ℤ)) :=
      charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin 1) ℤ) _)
    simp
  · obtain ⟨L, -, hL, -⟩ := hΓ 1
    obtain ⟨e, -, -, he, -⟩ := (hL 1).2 rfl
    exact absurd ((hL 0).1 (Γ.hasDeg_zero_of_isClosed hc he)) (by simp)
end GlobalTheory.CompanionTheory.Ar.Flat.FibLine
