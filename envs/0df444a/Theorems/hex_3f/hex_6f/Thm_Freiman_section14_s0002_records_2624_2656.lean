-- Prove2me | Theorems.hex_3f.hex_6f.Thm_Freiman_section14_s0002_records_2624_2656
-- name    : Freiman.section14_s0002_records_2624_2656
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:22:47.739658+00:00
-- url     : https://prove2.me/theorems/3f6ffd38-b718-4ba0-8716-c8b6aee2102e
-- title:
--   Freiman.section14_s0002_records_2624_2656
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 2624).take 32, section14RecordValid section14Catalog 2 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_records_2624_2656 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 2624).take 32, section14RecordValid section14Catalog 2 r := by sorry
