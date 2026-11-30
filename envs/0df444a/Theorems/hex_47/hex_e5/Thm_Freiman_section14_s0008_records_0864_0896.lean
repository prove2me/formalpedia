-- Prove2me | Theorems.hex_47.hex_e5.Thm_Freiman_section14_s0008_records_0864_0896
-- name    : Freiman.section14_s0008_records_0864_0896
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T07:09:18.739486+00:00
-- url     : https://prove2.me/theorems/47e589ad-9631-4e06-9a7a-ea81839cee6c
-- title:
--   Freiman.section14_s0008_records_0864_0896
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 864).take 32, section14RecordValid section14Catalog 8 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0008_records_0864_0896 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 864).take 32, section14RecordValid section14Catalog 8 r := by sorry
