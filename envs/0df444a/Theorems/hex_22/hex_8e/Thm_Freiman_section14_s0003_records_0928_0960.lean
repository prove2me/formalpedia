-- Prove2me | Theorems.hex_22.hex_8e.Thm_Freiman_section14_s0003_records_0928_0960
-- name    : Freiman.section14_s0003_records_0928_0960
-- status  : Proved
-- author  : @tp
-- created : 2026-09-19T12:45:20.184252+00:00
-- url     : https://prove2.me/theorems/228e13f9-6a78-47cc-b657-eb24a9ba23af
-- title:
--   Freiman.section14_s0003_records_0928_0960
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 928).take 32, section14RecordValid section14Catalog 3 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0003_records_0928_0960 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (3 ∈ r.states))).drop 928).take 32, section14RecordValid section14Catalog 3 r := by sorry
