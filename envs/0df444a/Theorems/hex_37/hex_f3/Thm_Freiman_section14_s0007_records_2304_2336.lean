-- Prove2me | Theorems.hex_37.hex_f3.Thm_Freiman_section14_s0007_records_2304_2336
-- name    : Freiman.section14_s0007_records_2304_2336
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T10:39:29.633725+00:00
-- url     : https://prove2.me/theorems/37f3c1d2-ccd7-4513-bdad-1e7c7ab19751
-- title:
--   Freiman.section14_s0007_records_2304_2336
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 2304).take 32, section14RecordValid section14Catalog 7 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0007_records_2304_2336 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (7 ∈ r.states))).drop 2304).take 32, section14RecordValid section14Catalog 7 r := by sorry
