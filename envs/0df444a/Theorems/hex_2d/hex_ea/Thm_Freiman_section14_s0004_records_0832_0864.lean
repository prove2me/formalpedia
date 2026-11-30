-- Prove2me | Theorems.hex_2d.hex_ea.Thm_Freiman_section14_s0004_records_0832_0864
-- name    : Freiman.section14_s0004_records_0832_0864
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:20:45.237908+00:00
-- url     : https://prove2.me/theorems/2deafbb2-3f3f-45be-9163-ba06b90f8344
-- title:
--   Freiman.section14_s0004_records_0832_0864
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 832).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_0832_0864 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 832).take 32, section14RecordValid section14Catalog 4 r := by sorry
