-- Prove2me | Theorems.hex_2d.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibLine_exists_line_curve
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FibLine.exists_line_curve
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:18:11.755343+00:00
-- url     : https://prove2.me/theorems/2db90310-3f44-4761-8a70-ca51dd665cf7
-- title:
--   Fib Line: exists line curve
-- statement:
--   The Fib Line construction uses the exists line curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L299-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L299-L341

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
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

theorem GlobalTheory.CompanionTheory.Ar.Flat.FibLine.exists_line_curve (o : Type) [CommRing o] [IsDomain o] (k : Type) [Field k] [Algebra o k] (ϖ : o)
    (hϖ : algebraMap o k ϖ = 0) :
    ∃ ξ : Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin 1) o))) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 1)) o), IsCptGen ξ ∧
      ∃ Γ : FibreCurve ξ (algebraMap o _ ϖ), ∀ d : ℕ, ∃ L : Lat ξ (FractionRing (MvPolynomial (Fin 1) o)),
        L.IsVB 1 ⊤ ∧ (∀ n : ℤ, Γ.HasDeg L n ↔ n = d) ∧ (d ≠ 0 → ¬ NumTrivMod L (algebraMap o _ ϖ)) := by sorry
