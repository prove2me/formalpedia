-- Prove2me | Theorems.hex_2c.hex_35.Thm_GlobalTheory_EtC_FactorExt_intCast_surj
-- name    : GlobalTheory.EtC.FactorExt.intCast_surj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:20:17.96915+00:00
-- url     : https://prove2.me/theorems/2c354552-00ff-58b0-9548-f0dfbadd1de6
-- title:
--   Factor Ext: int Cast surj
-- statement:
--   The Factor Ext construction uses the int Cast surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFactorThroughExtendScalarsZmod.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFactorThroughExtendScalarsZmod.lean#L11-L14

import Mathlib
import Definitions.hex_90.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendScalarsUliftHomAdditive
import Definitions.hex_d2.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorThroughExtendScalarsZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.FactorExt

theorem GlobalTheory.EtC.FactorExt.intCast_surj (Q : ℕ) : Function.Surjective (Int.cast : ℤ → ULift.{1} (ZMod Q)) := by sorry
