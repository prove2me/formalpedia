-- Prove2me | Theorems.hex_0d.hex_6a.Thm_Freiman_section14_s0012_records_0864_0896
-- name    : Freiman.section14_s0012_records_0864_0896
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T04:39:05.174994+00:00
-- url     : https://prove2.me/theorems/0d6ad249-0ec0-4f3e-9bbb-1e80b3b1df22
-- title:
--   Freiman.section14_s0012_records_0864_0896
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (12 ∈ r.states))).drop 864).take 32, section14RecordValid section14Catalog 12 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0012_records_0864_0896 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (12 ∈ r.states))).drop 864).take 32, section14RecordValid section14Catalog 12 r := by sorry
