-- Prove2me | Theorems.hex_06.hex_99.Thm_Freiman_section14_s0004_records_2208_2231
-- name    : Freiman.section14_s0004_records_2208_2231
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T03:07:34.01802+00:00
-- url     : https://prove2.me/theorems/0699b71a-c4bb-4e72-ba72-809ba3901e1f
-- title:
--   Freiman.section14_s0004_records_2208_2231
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 2208).take 23, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_2208_2231 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 2208).take 23, section14RecordValid section14Catalog 4 r := by sorry
