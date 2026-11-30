-- Prove2me | Theorems.hex_41.hex_0f.Thm_Freiman_section14_s0008_records_2528_2560
-- name    : Freiman.section14_s0008_records_2528_2560
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T08:06:47.754854+00:00
-- url     : https://prove2.me/theorems/410f0aeb-3012-40ba-9773-9ff1c0d87aae
-- title:
--   Freiman.section14_s0008_records_2528_2560
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 2528).take 32, section14RecordValid section14Catalog 8 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0008_records_2528_2560 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (8 ∈ r.states))).drop 2528).take 32, section14RecordValid section14Catalog 8 r := by sorry
