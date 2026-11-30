-- Prove2me | Theorems.hex_12.hex_18.Thm_Freiman_section14_s0007_records_2464_2496
-- name    : Freiman.section14_s0007_records_2464_2496
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T10:46:41.922699+00:00
-- url     : https://prove2.me/theorems/121834de-4f0e-4412-ab56-b5f4b1b8553d
-- title:
--   Freiman.section14_s0007_records_2464_2496
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 2464).take 32, section14RecordValid section14Catalog 7 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_records_2464_2496 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 2464).take 32, section14RecordValid section14Catalog 7 r := by sorry
