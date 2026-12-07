-- Prove2me | Theorems.hex_30.hex_93.Thm_GlobalTheory_CompanionTheory_GL2LocalData_RealWhittakerFirst_Push_measurable_uR
-- name    : GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push.measurable_uR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:12:22.859362+00:00
-- url     : https://prove2.me/theorems/3093fc21-d6ae-5f83-8cb0-beff95a3c139
-- title:
--   Push: measurable u R
-- statement:
--   The Push construction uses the measurable u R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUR.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUR.lean#L52-L58

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
import Definitions.hex_4c.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex
open Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push

theorem GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.Push.measurable_uR (ε : Bool) : Measurable (uR ε) := by sorry
