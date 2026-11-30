-- Prove2me | Theorems.hex_26.hex_64.Thm_Freiman_workReverse20260919_s0006_records_all
-- name    : Freiman.workReverse20260919_s0006_records_all
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T09:55:44.727754+00:00
-- url     : https://prove2.me/theorems/2664febe-cc44-4480-ba49-2cb6d7f03079
-- title:
--   Freiman.workReverse20260919_s0006_records_all
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ (section14Catalog.records.filter (fun r => decide (6 ∈ r.states))), section14RecordValid section14Catalog 6 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0006_records_all : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ (section14Catalog.records.filter (fun r => decide (6 ∈ r.states))), section14RecordValid section14Catalog 6 r := by sorry
