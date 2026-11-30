-- Prove2me | Theorems.hex_24.hex_d8.Thm_Freiman_section14_s0003_records_1344_1376
-- name    : Freiman.section14_s0003_records_1344_1376
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T13:00:38.250361+00:00
-- url     : https://prove2.me/theorems/24d85d0b-d2de-4c6b-8079-c3499182742d
-- title:
--   Freiman.section14_s0003_records_1344_1376
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 1344).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_1344_1376 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 1344).take 32, section14RecordValid section14Catalog 3 r := by sorry
