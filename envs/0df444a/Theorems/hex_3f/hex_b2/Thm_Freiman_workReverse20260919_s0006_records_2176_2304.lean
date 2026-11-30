-- Prove2me | Theorems.hex_3f.hex_b2.Thm_Freiman_workReverse20260919_s0006_records_2176_2304
-- name    : Freiman.workReverse20260919_s0006_records_2176_2304
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:43:45.053384+00:00
-- url     : https://prove2.me/theorems/3fb23d3e-c681-4aa2-be73-5a1956c7e88e
-- title:
--   Freiman.workReverse20260919_s0006_records_2176_2304
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 2176).take 128, section14RecordValid section14Catalog 6 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0006_records_2176_2304 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (6 ∈ r.states))).drop 2176).take 128, section14RecordValid section14Catalog 6 r := by sorry
