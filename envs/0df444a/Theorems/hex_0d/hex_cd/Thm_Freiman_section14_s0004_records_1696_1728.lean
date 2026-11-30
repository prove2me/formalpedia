-- Prove2me | Theorems.hex_0d.hex_cd.Thm_Freiman_section14_s0004_records_1696_1728
-- name    : Freiman.section14_s0004_records_1696_1728
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:51:09.686459+00:00
-- url     : https://prove2.me/theorems/0dcd7c0f-5658-4e87-bd66-b18a619288d0
-- title:
--   Freiman.section14_s0004_records_1696_1728
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1696).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_1696_1728 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 1696).take 32, section14RecordValid section14Catalog 4 r := by sorry
