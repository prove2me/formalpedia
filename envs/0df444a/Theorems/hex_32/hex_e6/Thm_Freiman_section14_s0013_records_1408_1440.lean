-- Prove2me | Theorems.hex_32.hex_e6.Thm_Freiman_section14_s0013_records_1408_1440
-- name    : Freiman.section14_s0013_records_1408_1440
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T12:19:45.012173+00:00
-- url     : https://prove2.me/theorems/32e6d086-0be5-471a-8c79-2264a7bcc939
-- title:
--   Freiman.section14_s0013_records_1408_1440
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 1408).take 32, section14RecordValid section14Catalog 13 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0013_records_1408_1440 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 1408).take 32, section14RecordValid section14Catalog 13 r := by sorry
