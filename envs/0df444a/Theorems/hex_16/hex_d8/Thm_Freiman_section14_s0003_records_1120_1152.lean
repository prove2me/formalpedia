-- Prove2me | Theorems.hex_16.hex_d8.Thm_Freiman_section14_s0003_records_1120_1152
-- name    : Freiman.section14_s0003_records_1120_1152
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T12:53:07.272817+00:00
-- url     : https://prove2.me/theorems/16d8cac2-2311-4071-98d0-3973029e0d34
-- title:
--   Freiman.section14_s0003_records_1120_1152
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 1120).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_1120_1152 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 1120).take 32, section14RecordValid section14Catalog 3 r := by sorry
