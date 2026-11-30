-- Prove2me | Theorems.hex_06.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibLine_line_deg
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FibLine.line_deg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:17:15.846714+00:00
-- url     : https://prove2.me/theorems/063cd1c9-14b1-4770-8736-7047b1b1720d
-- title:
--   Fib Line: line deg
-- statement:
--   The Fib Line construction uses the line deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L204-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/GenericCentreSpecializes.lean#L204-L293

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
open MvPolynomial HomogeneousLocalization ProjCoord
attribute [local instance] MvPolynomial.gradedAlgebra
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.CompanionTheory.Ar.Flat.FibLine.line_deg (x : Option (Fin 1) → Ω) (hx : ∀ c, x c ≠ 0)
    (hinj : ∀ (n : ℕ) (g : MvPolynomial (Option (Fin 1)) o), g.IsHomogeneous n → aeval x g = 0 → g = 0)
    (ξ : Spec (CommRingCat.of Ω) ⟶ Proj (homogeneousSubmodule (Option (Fin 1)) o)) (hξ : IsCptGen ξ)
    (e : ∀ c, ξ = CptModel.pt (chartEval x c (hx c)) ≫ Proj.awayι _ (X c) (X_mem c) one_pos)
    (k : Type) [Field k] [Algebra o k] (ϖ : o) (hϖ : algebraMap o k ϖ = 0) :
    ∃ Γ : FibreCurve ξ (algebraMap o Ω ϖ), ∀ (d : ℕ) (L : Lat ξ Ω),
      (∀ (p : Cpt ξ) c, InChart ξ x c p → L p = Submodule.span (regAt ξ p) {x c ^ d}) →
      ∀ n : ℤ, Γ.HasDeg L n ↔ n = d := by sorry
