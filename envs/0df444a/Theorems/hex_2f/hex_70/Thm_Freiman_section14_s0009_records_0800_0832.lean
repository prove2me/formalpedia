-- Prove2me | Theorems.hex_2f.hex_70.Thm_Freiman_section14_s0009_records_0800_0832
-- name    : Freiman.section14_s0009_records_0800_0832
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T20:17:13.129979+00:00
-- url     : https://prove2.me/theorems/2f70c54c-1370-4d8a-b23c-be3f6003a3fa
-- title:
--   Freiman.section14_s0009_records_0800_0832
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 800).take 32, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_0800_0832 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 800).take 32, section14RecordValid section14Catalog 9 r := by sorry
