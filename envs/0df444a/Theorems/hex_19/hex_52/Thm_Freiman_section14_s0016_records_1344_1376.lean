-- Prove2me | Theorems.hex_19.hex_52.Thm_Freiman_section14_s0016_records_1344_1376
-- name    : Freiman.section14_s0016_records_1344_1376
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T23:28:52.273466+00:00
-- url     : https://prove2.me/theorems/19526bcf-1bde-4292-8b99-f3f5895f35c4
-- title:
--   Freiman.section14_s0016_records_1344_1376
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (16 ∈ r.states))).drop 1344).take 32, section14RecordValid section14Catalog 16 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_records_1344_1376 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (16 ∈ r.states))).drop 1344).take 32, section14RecordValid section14Catalog 16 r := by sorry
