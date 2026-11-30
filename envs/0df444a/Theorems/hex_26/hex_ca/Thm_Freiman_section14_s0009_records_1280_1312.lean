-- Prove2me | Theorems.hex_26.hex_ca.Thm_Freiman_section14_s0009_records_1280_1312
-- name    : Freiman.section14_s0009_records_1280_1312
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T20:36:59.320908+00:00
-- url     : https://prove2.me/theorems/26ca2e85-1c75-49b0-867b-2943d17e01cc
-- title:
--   Freiman.section14_s0009_records_1280_1312
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 1280).take 32, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_1280_1312 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 1280).take 32, section14RecordValid section14Catalog 9 r := by sorry
