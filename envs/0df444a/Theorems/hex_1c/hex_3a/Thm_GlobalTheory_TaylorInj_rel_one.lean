-- Prove2me | Theorems.hex_1c.hex_3a.Thm_GlobalTheory_TaylorInj_rel_one
-- name    : GlobalTheory.TaylorInj.rel_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-11T05:51:13.648038+00:00
-- url     : https://prove2.me/theorems/1c3a61e0-3a88-54cc-abcf-cae661252237
-- title:
--   Taylor Inj: rel one
-- statement:
--   The Taylor Inj construction uses the rel one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L81-L82

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
import Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
import Theorems.hex_12.hex_16.Thm_GlobalTheory_Ex_NumD_Hom_rel_one
import Theorems.hex_68.hex_90.Thm_GlobalTheory_Ex_NumD_Iso_rel_one
import Theorems.hex_65.hex_db.Thm_GlobalTheory_LevelOfPairing_rel_one
import Theorems.hex_4b.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TaylorInj
variable {σ S : Type} [CommRing S]

theorem GlobalTheory.TaylorInj.rel_one : Rel 0 (1 : MvPowerSeries σ S) 1 := by sorry
