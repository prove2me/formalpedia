-- Prove2me | Theorems.hex_3e.hex_fe.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_deg_formula
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter.deg_formula
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:41:00.66927+00:00
-- url     : https://prove2.me/theorems/3efeec94-c257-5ec7-88e7-4481ccae9d22
-- title:
--   Logarithmic Differential Character: deg formula
-- statement:
--   The Logarithmic Differential Character construction uses the deg formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LinePeriodExponential.lean#L200-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/HeightDefect/LinePeriodExponential.lean#L200-L223

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E}
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter.deg_formula (h : KeyDegreeSt) (x : KeyIn K) (oa od : HeightOneSpectrum (𝓞 K) → ℤ) (nth nη : (K →+* ℂ) → ℝ)
    (h₁ : ∀ 𝔭, ∃ a M, KeyPow.IsLocalModel x 𝔭 a M ∧
      𝔭.valuation K a = WithZero.exp (-oa 𝔭) ∧ 𝔭.valuation K M.det = WithZero.exp (-od 𝔭))
    (h₂ : ∀ σ : K →+* ℂ, ∃ x' : KeyIn ℂ, KeyPB x' x σ ∧ KeyPow.IsArchNorm x' (nth σ) (nη σ))
    (ha : (Function.support oa).Finite) (hd : (Function.support od).Finite) :
    IsDegDe x ((1 / 2) * ((∑ᶠ 𝔭, (od 𝔭 : ℝ) * Real.log (Ideal.absNorm 𝔭.asIdeal) -
      (1 / 2) * ∑ σ, Real.log (nη σ)) / Module.finrank ℚ K) + x.P.g / 4 * Real.log (2 * Real.pi)) := by sorry
