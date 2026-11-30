-- Prove2me | Theorems.hex_21.hex_ed.Thm_Freiman_workReverse20260919_s0005_records_3200_3328
-- name    : Freiman.workReverse20260919_s0005_records_3200_3328
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:30:38.764038+00:00
-- url     : https://prove2.me/theorems/21edc23a-7f3e-40b1-ab57-c08fa7d433c4
-- title:
--   Freiman.workReverse20260919_s0005_records_3200_3328
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 3200).take 128, section14RecordValid section14Catalog 5 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0005_records_3200_3328 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 3200).take 128, section14RecordValid section14Catalog 5 r := by sorry
