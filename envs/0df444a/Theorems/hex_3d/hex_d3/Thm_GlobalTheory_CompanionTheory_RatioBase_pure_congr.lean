-- Prove2me | Theorems.hex_3d.hex_d3.Thm_GlobalTheory_CompanionTheory_RatioBase_pure_congr
-- name    : GlobalTheory.CompanionTheory.RatioBase.pure_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:06:24.297488+00:00
-- url     : https://prove2.me/theorems/3dd30744-44af-54d6-815e-0d0c83656821
-- title:
--   Ratio Base: pure congr
-- statement:
--   The Ratio Base construction uses the pure congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L543-L547
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L543-L547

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
variable {S : Finset (HeightOneSpectrum (𝓞 F))} {G : Ainf F → ℝ} {g : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ}
  {e : HeightOneSpectrum (𝓞 F) → ℝ}

theorem GlobalTheory.CompanionTheory.RatioBase.pure_congr {w w' : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ} (a : (AF F)ˣ)
    (h : ∀ x : Off S, w x.1 ((a : AF F).2 x.1) = w' x.1 ((a : AF F).2 x.1)) :
    PositivityTheory.Rg.Base1.pure S G g w a = PositivityTheory.Rg.Base1.pure S G g w' a := by sorry
