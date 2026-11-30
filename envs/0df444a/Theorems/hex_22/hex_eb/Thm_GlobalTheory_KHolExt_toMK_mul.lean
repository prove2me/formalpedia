-- Prove2me | Theorems.hex_22.hex_eb.Thm_GlobalTheory_KHolExt_toMK_mul
-- name    : GlobalTheory.KHolExt.toMK_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:34:41.861051+00:00
-- url     : https://prove2.me/theorems/22eb9d94-dddc-403c-a23a-39edf424a00a
-- title:
--   KHol Ext: to MK mul
-- statement:
--   The KHol Ext construction uses the to MK mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoefExtendsHolomorphically.lean#L81-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CoefExtendsHolomorphically.lean#L81-L81

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefExtendsHolomorphically
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.KHolExt
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.KHolExt.toMK_mul (g k : KG ε) : toMK (g * k) = toMK g * toMK k := by sorry
