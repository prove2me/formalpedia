-- Prove2me | Theorems.hex_46.hex_7b.Thm_GlobalTheory_TaylorInj_foldr_ite
-- name    : GlobalTheory.TaylorInj.foldr_ite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:38:42.655748+00:00
-- url     : https://prove2.me/theorems/467b9fe2-e228-51cc-8ded-0b4fec3c2760
-- title:
--   Taylor Inj: foldr ite
-- statement:
--   The Taylor Inj construction uses the foldr ite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L9-L17

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
import Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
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

theorem GlobalTheory.TaylorInj.foldr_ite {A : Type} {n : ℕ} (D : A → A) (a : Fin n) (f : A) (l : List (Fin n)) :
    l.foldr (fun i g => if i = a then D g else g) f = D^[l.count a] f := by sorry
