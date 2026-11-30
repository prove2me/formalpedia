-- Prove2me | Theorems.hex_0d.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_coordTie_charts
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces.coordTie_charts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:39:49.144043+00:00
-- url     : https://prove2.me/theorems/0d8d0af6-4b96-4638-b790-ec43ab993553
-- title:
--   Projective Line Places: coord Tie charts
-- statement:
--   The Projective Line Places construction uses the coord Tie charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ProjectiveLinePlaceTrivialOnConstants.lean#L195-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ProjectiveLinePlaceTrivialOnConstants.lean#L195-L278

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_ee.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsCoordsAtOfCoordTie
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
open MvPolynomial HomogeneousLocalization ProjCoord
attribute [local instance] MvPolynomial.gradedAlgebra
variable {o κ Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces.coordTie_charts (x : κ → Ω) (hx : ∀ c, x c ≠ 0) (c₀ : κ)
    (hinj : ∀ (n : ℕ) (g : MvPolynomial κ o), g.IsHomogeneous n → aeval x g = 0 → g = 0)
    (hgen : ∀ a : Ω, ∃ u ∈ Algebra.adjoin o (Set.range fun j => x j / x c₀),
      ∃ v ∈ Algebra.adjoin o (Set.range fun j => x j / x c₀), v ≠ 0 ∧ a * v = u) :
    ∃ ξ : Spec (CommRingCat.of Ω) ⟶ Proj (homogeneousSubmodule κ o), CoordTie o ξ x ∧ ∀ c,
      ξ = CptModel.pt (chartEval x c (hx c)) ≫ Proj.awayι _ (X c) (X_mem c) one_pos := by sorry
