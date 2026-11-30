-- Prove2me | Theorems.hex_2e.hex_5d.Thm_Freiman_section14_s0004_records_0576_0608
-- name    : Freiman.section14_s0004_records_0576_0608
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:14:23.836319+00:00
-- url     : https://prove2.me/theorems/2e5dfce8-0d9a-4a35-9060-6da60c6d17ae
-- title:
--   Freiman.section14_s0004_records_0576_0608
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 576).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_0576_0608 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 576).take 32, section14RecordValid section14Catalog 4 r := by sorry
