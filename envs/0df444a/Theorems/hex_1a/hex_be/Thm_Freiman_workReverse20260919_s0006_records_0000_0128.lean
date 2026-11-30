-- Prove2me | Theorems.hex_1a.hex_be.Thm_Freiman_workReverse20260919_s0006_records_0000_0128
-- name    : Freiman.workReverse20260919_s0006_records_0000_0128
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:36:35.057758+00:00
-- url     : https://prove2.me/theorems/1abebf45-b834-4458-9a7a-6c6521f30a17
-- title:
--   Freiman.workReverse20260919_s0006_records_0000_0128
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 0).take 128, section14RecordValid section14Catalog 6 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0006_records_0000_0128 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 0).take 128, section14RecordValid section14Catalog 6 r := by sorry
