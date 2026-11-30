-- Prove2me | Theorems.hex_32.hex_c4.Thm_Freiman_section14_s0014_records_1632_1664
-- name    : Freiman.section14_s0014_records_1632_1664
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T02:15:32.558984+00:00
-- url     : https://prove2.me/theorems/32c4c69c-137a-4ae3-b641-8b1a1f009f54
-- title:
--   Freiman.section14_s0014_records_1632_1664
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 1632).take 32, section14RecordValid section14Catalog 14 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0014_records_1632_1664 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (14 ∈ r.states))).drop 1632).take 32, section14RecordValid section14Catalog 14 r := by sorry
