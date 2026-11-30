-- Prove2me | Theorems.hex_1e.hex_20.Thm_Freiman_section14_s0010_records_2048_2080
-- name    : Freiman.section14_s0010_records_2048_2080
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T17:52:05.958893+00:00
-- url     : https://prove2.me/theorems/1e2094c9-a0fd-4c14-8ed1-727f3f6513e6
-- title:
--   Freiman.section14_s0010_records_2048_2080
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (10 ∈ r.states))).drop 2048).take 32, section14RecordValid section14Catalog 10 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0010_records_2048_2080 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (10 ∈ r.states))).drop 2048).take 32, section14RecordValid section14Catalog 10 r := by sorry
