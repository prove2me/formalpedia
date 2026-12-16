-- Prove2me | Theorems.hex_00.hex_04.Thm_GlobalTheory_TaylorInj_rel_pow
-- name    : GlobalTheory.TaylorInj.rel_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:39:45.823885+00:00
-- url     : https://prove2.me/theorems/0004d278-15dd-5656-9039-12fb27ffea62
-- title:
--   Taylor Inj: rel pow
-- statement:
--   The Taylor Inj construction uses the rel pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L84-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L84-L90

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
import Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
import Theorems.hex_06.hex_b2.Thm_GlobalTheory_Ex_LabelsAllLevels_rel_pow
import Theorems.hex_49.hex_b3.Thm_GlobalTheory_LabelsAgree_rel_pow
import Theorems.hex_53.hex_68.Thm_GlobalTheory_LevelOfPairing_rel_pow
import Theorems.hex_e4.hex_ed.Thm_GlobalTheory_RelationPowers_rel_pow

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

theorem GlobalTheory.TaylorInj.rel_pow {a : ℕ} {F G : MvPowerSeries σ S} (h : Rel a F G) (k : ℕ) :
    Rel (a * k) (F ^ k) (G ^ k) := by sorry
