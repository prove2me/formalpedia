-- Prove2me | Theorems.hex_3a.hex_84.Thm_GlobalTheory_CompanionTheory_PiVec_redSize_zero
-- name    : GlobalTheory.CompanionTheory.PiVec.redSize_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T02:17:01.572501+00:00
-- url     : https://prove2.me/theorems/3a84f72d-9ac0-5123-b0f1-07c7f25b82f2
-- title:
--   Pi Vec: red Size zero
-- statement:
--   The Pi Vec construction uses the red Size zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RedSizeRatGLMul.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RedSizeRatGLMul.lean#L39-L43

import Mathlib
import Definitions.hex_fb.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleCoordinatesBoundedRise
import Definitions.hex_9e.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RedSizeRatGLMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1 PositivityTheory.Rg.BcB.Desc
open GroundTheory.Automorphic.Reduction (adelicBorel maxCompact posIdele diagUnits)
open scoped ENNReal
attribute [local instance] borelH
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PiVec
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.PiVec.redSize_zero (g : GA E 0) : redSize g = 0 := by sorry
