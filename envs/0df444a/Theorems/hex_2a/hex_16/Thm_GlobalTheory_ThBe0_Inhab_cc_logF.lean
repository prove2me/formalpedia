-- Prove2me | Theorems.hex_2a.hex_16.Thm_GlobalTheory_ThBe0_Inhab_cc_logF
-- name    : GlobalTheory.ThBe0.Inhab.cc_logF
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:57:49.549222+00:00
-- url     : https://prove2.me/theorems/2a166c2c-95dc-5a08-a5e6-107e06707410
-- title:
--   Inhab: cc log F
-- statement:
--   The Inhab construction uses the cc log F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasSubstPairPadicComplexOfConstantCoeffZero.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HasSubstPairPadicComplexOfConstantCoeffZero.lean#L46-L47

import Mathlib
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Definitions.hex_97.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvNegLogMvMul
import Definitions.hex_7b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HasSubstPairPadicComplexOfConstantCoeffZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThBe0 GlobalTheory.ThBe0.Inhab
open MvPowerSeries Formalism.FG.InjVAux GlobalTheory.SubringSeries Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric GlobalTheory.ThBe0
variable {l : ℕ} [hl : Fact l.Prime] {κ : Type}

theorem GlobalTheory.ThBe0.Inhab.cc_logF : PowerSeries.constantCoeff (logF l) = 0 := by sorry
