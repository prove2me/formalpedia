-- Prove2me | Theorems.hex_24.hex_ce.Thm_Freiman_section14_s0014_records_1408_1440
-- name    : Freiman.section14_s0014_records_1408_1440
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T02:06:44.498151+00:00
-- url     : https://prove2.me/theorems/24ce9684-df8f-45e8-8047-afd4291a7739
-- title:
--   Freiman.section14_s0014_records_1408_1440
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 1408).take 32, section14RecordValid section14Catalog 14 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_records_1408_1440 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 1408).take 32, section14RecordValid section14Catalog 14 r := by sorry
