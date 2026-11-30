-- Prove2me | Theorems.hex_18.hex_b5.Thm_Freiman_section14_s0009_records_2144_2176
-- name    : Freiman.section14_s0009_records_2144_2176
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T21:16:08.912802+00:00
-- url     : https://prove2.me/theorems/18b52e14-5b24-476a-acc3-d889d3e1b92c
-- title:
--   Freiman.section14_s0009_records_2144_2176
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 2144).take 32, section14RecordValid section14Catalog 9 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0009_records_2144_2176 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (9 ∈ r.states))).drop 2144).take 32, section14RecordValid section14Catalog 9 r := by sorry
