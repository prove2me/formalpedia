-- Prove2me | Theorems.hex_2f.hex_1e.Thm_Freiman_section14_s0003_records_1504_1536
-- name    : Freiman.section14_s0003_records_1504_1536
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T13:07:05.218082+00:00
-- url     : https://prove2.me/theorems/2f1e0583-97bf-44a8-93d5-a32a5118e761
-- title:
--   Freiman.section14_s0003_records_1504_1536
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 1504).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_1504_1536 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 1504).take 32, section14RecordValid section14Catalog 3 r := by sorry
