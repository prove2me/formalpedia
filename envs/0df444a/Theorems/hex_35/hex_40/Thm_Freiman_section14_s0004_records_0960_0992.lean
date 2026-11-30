-- Prove2me | Theorems.hex_35.hex_40.Thm_Freiman_section14_s0004_records_0960_0992
-- name    : Freiman.section14_s0004_records_0960_0992
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T02:25:38.853482+00:00
-- url     : https://prove2.me/theorems/35405157-6c52-4384-9ad1-a58bc229b43b
-- title:
--   Freiman.section14_s0004_records_0960_0992
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 960).take 32, section14RecordValid section14Catalog 4 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0004_records_0960_0992 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (4 ∈ r.states))).drop 960).take 32, section14RecordValid section14Catalog 4 r := by sorry
