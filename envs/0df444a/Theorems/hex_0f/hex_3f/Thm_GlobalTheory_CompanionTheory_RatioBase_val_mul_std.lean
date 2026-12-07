-- Prove2me | Theorems.hex_0f.hex_3f.Thm_GlobalTheory_CompanionTheory_RatioBase_val_mul_std
-- name    : GlobalTheory.CompanionTheory.RatioBase.val_mul_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:05:27.338705+00:00
-- url     : https://prove2.me/theorems/0f3fff69-d775-5fe3-913f-785cc8300b19
-- title:
--   Ratio Base: val mul std
-- statement:
--   The Ratio Base construction uses the val mul std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L273-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDensityRatioFormula.lean#L273-L277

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

theorem GlobalTheory.CompanionTheory.RatioBase.val_mul_std (a u : (AF F)ˣ) (hu : u ∈ IdeleGroup.standardOpenSubgroup F) (v : HeightOneSpectrum (𝓞 F)) :
    Valued.v (((a * u : (AF F)ˣ) : AF F).2 v) = Valued.v ((a : AF F).2 v) := by sorry
