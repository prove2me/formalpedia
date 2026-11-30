-- Prove2me | Theorems.hex_17.hex_d4.Thm_Freiman_section14_s0009_records_1472_1504
-- name    : Freiman.section14_s0009_records_1472_1504
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T20:46:24.60959+00:00
-- url     : https://prove2.me/theorems/17d494f0-6103-4e3b-8593-3b3ebdc2c785
-- title:
--   Freiman.section14_s0009_records_1472_1504
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 1472).take 32, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_1472_1504 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 1472).take 32, section14RecordValid section14Catalog 9 r := by sorry
