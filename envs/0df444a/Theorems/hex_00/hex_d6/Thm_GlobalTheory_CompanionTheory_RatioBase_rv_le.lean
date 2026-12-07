-- Prove2me | Theorems.hex_00.hex_d6.Thm_GlobalTheory_CompanionTheory_RatioBase_rv_le
-- name    : GlobalTheory.CompanionTheory.RatioBase.rv_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:50.778774+00:00
-- url     : https://prove2.me/theorems/00d6af0e-9d13-54b8-a80c-797e3877cccd
-- title:
--   Ratio Base: rv le
-- statement:
--   The Ratio Base construction uses the rv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L135-L138

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_41.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensityRatioFormula
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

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

theorem GlobalTheory.CompanionTheory.RatioBase.rv_le {v : HeightOneSpectrum (𝓞 F)} {e : ℝ} (he : e = 0 ∨ e = 1 ∨ e = -1) (s : Fv F v) : rv v e s ≤ rv v 1 s := by sorry
