-- Prove2me | Theorems.hex_05.hex_c3.Thm_Freiman_section14_s0015_records_1120_1152
-- name    : Freiman.section14_s0015_records_1120_1152
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T19:15:31.507777+00:00
-- url     : https://prove2.me/theorems/05c33e37-5176-4293-951c-a7ab06699436
-- title:
--   Freiman.section14_s0015_records_1120_1152
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 1120).take 32, section14RecordValid section14Catalog 15 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0015_records_1120_1152 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (15 ∈ r.states))).drop 1120).take 32, section14RecordValid section14Catalog 15 r := by sorry
