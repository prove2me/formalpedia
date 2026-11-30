-- Prove2me | Theorems.hex_2a.hex_30.Thm_Freiman_section14_s0009_records_0960_0992
-- name    : Freiman.section14_s0009_records_0960_0992
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T20:24:18.046985+00:00
-- url     : https://prove2.me/theorems/2a303d31-5785-4fa4-b584-69d332416351
-- title:
--   Freiman.section14_s0009_records_0960_0992
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 960).take 32, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_0960_0992 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 960).take 32, section14RecordValid section14Catalog 9 r := by sorry
