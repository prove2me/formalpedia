-- Prove2me | Theorems.hex_24.hex_01.Thm_GlobalTheory_T_siegel_transform_symplectic_imaginary
-- name    : GlobalTheory.T.siegel_transform_symplectic_imaginary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T17:31:35.581808+00:00
-- url     : https://prove2.me/theorems/240101af-9afc-5c58-bc5d-879585879083
-- title:
--   T: siegel transform symplectic imaginary
-- statement:
--   The T construction uses the siegel transform symplectic imaginary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelTransformSymplecticImaginaryStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SiegelTransformSymplecticImaginaryStatement.lean#L9-L10

import Mathlib
import Definitions.hex_06.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelTransformSymplecticImaginary
import Definitions.hex_48.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BigZe
import Definitions.hex_13.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelTransformSymplecticImaginaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.Cusp.Univ
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_transform_symplectic_imaginary : ∀ {I : Type} [Fintype I] [DecidableEq I] (Z : Matrix I I ℂ), Zᵀ = Z → (1 - Zᴴ * Z).PosDef → ∀ z w : I → ℂ, (tz Z z ⬝ᵥ (1 - Zᴴ * Z)⁻¹ *ᵥ star (tz Z w)).im = (z ⬝ᵥ star w).im := by sorry
