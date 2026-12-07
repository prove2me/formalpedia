-- Prove2me | Theorems.hex_11.hex_e9.Thm_GlobalTheory_CompanionTheory_RatioBase_rest_congr
-- name    : GlobalTheory.CompanionTheory.RatioBase.rest_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:15.57057+00:00
-- url     : https://prove2.me/theorems/11e93f2a-c72c-5c9f-ad58-4487b8d11c73
-- title:
--   Ratio Base: rest congr
-- statement:
--   The Ratio Base construction uses the rest congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L320-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L320-L325

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RatioBase
variable {F : Type} [Field F] [NumberField F]
attribute [-instance] HeckeCharacterZeroLocus.SiegelWeilU.measAF

theorem GlobalTheory.CompanionTheory.RatioBase.rest_congr {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g w w' : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
    (x₀ : Off S) (h : ∀ x : Off S, x ≠ x₀ → w x.1 = w' x.1) (a : (AF F)ˣ) : rest S G g w x₀ a = rest S G g w' x₀ a := by sorry
