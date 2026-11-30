-- Prove2me | Theorems.hex_1d.hex_ad.Thm_Freiman_section14_s0016_records_0704_0736
-- name    : Freiman.section14_s0016_records_0704_0736
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T23:02:34.553866+00:00
-- url     : https://prove2.me/theorems/1dad748c-756f-48dc-8071-6d77a58bf249
-- title:
--   Freiman.section14_s0016_records_0704_0736
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (16 ∈ r.states))).drop 704).take 32, section14RecordValid section14Catalog 16 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0016_records_0704_0736 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (16 ∈ r.states))).drop 704).take 32, section14RecordValid section14Catalog 16 r := by sorry
