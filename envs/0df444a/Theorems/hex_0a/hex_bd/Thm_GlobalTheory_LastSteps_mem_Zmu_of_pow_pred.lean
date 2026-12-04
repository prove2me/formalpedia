-- Prove2me | Theorems.hex_0a.hex_bd.Thm_GlobalTheory_LastSteps_mem_Zmu_of_pow_pred
-- name    : GlobalTheory.LastSteps.mem_Zmu_of_pow_pred
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:56:56.360537+00:00
-- url     : https://prove2.me/theorems/0abd3d96-e7a2-5463-b5fe-e573da531936
-- title:
--   Last Steps: mem Zmu of pow pred
-- statement:
--   The Last Steps construction uses the mem Zmu of pow pred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemZmuOfPowPred.lean#L20-L21

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_9b.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FourierColumnIndicator
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator
noncomputable section
open GlobalTheory GlobalTheory.LastSteps
variable {K : Type} [Field K]

theorem GlobalTheory.LastSteps.mem_Zmu_of_pow_pred {g : ℕ} {ζ : K} (h : ζ ^ (g - 1) = 1) : ζ ∈ Zmu K g := by sorry
