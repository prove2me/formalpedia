-- Prove2me | Theorems.hex_09.hex_3b.Thm_FairSelling_PotTPS_QStage_disjoint_pool_bundle
-- name    : FairSelling.PotTPS.QStage.disjoint_pool_bundle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T02:02:08.032453+00:00
-- url     : https://prove2.me/theorems/093b27a2-c7c3-4f23-86fe-6818aaed42c3
-- title:
--   QStage: disjoint pool bundle
-- statement:
--   The QStage construction uses the disjoint pool bundle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxPot.lean#L221-L224
-- source:
--   https://github.com/yotam-gafni/FairAllocationWithOptionalSelling/blob/daed8afbbc6b4da634e8cbffa11e861f99533f56/RequestProject/TPSSefxPot.lean#L221-L224

import Mathlib
import Definitions.hex_ec.hex_4f.Def_RequestProject_TPSSefxConfig
import Definitions.hex_1b.hex_6b.Def_RequestProject_TPSSefxStep
import Definitions.hex_74.hex_05.Def_RequestProject_TPSSefxPot
import Theorems.hex_4b.hex_73.Thm_FairSelling_ChargeTPS_CStage_disjoint_pool_bundle

set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.PotTPS
open ChargeTPS
variable {G : Type*} [Fintype G] [DecidableEq G] {n : ℕ}
open FairSelling.PotTPS.QStage
variable (v : Fin n → G → ℝ) (p : G → ℝ) (eps : ℝ)

theorem FairSelling.PotTPS.QStage.disjoint_pool_bundle (s : QStage G n) (i : Fin n) : Disjoint s.pool (s.bundle i) := by sorry
