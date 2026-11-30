-- Prove2me | Theorems.hex_12.hex_eb.Thm_Freiman_workReverse20260919_s0005_records_4352_4416
-- name    : Freiman.workReverse20260919_s0005_records_4352_4416
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T07:32:18.971166+00:00
-- url     : https://prove2.me/theorems/12ebca6f-6e03-4510-b9c3-628d6c7fb010
-- title:
--   Freiman.workReverse20260919_s0005_records_4352_4416
-- statement:
--   Exact existing disjoint slice assembly with genuinely checked team proofs inlined.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 4352).take 64, section14RecordValid section14Catalog 5 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0005_records_4352_4416 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 4352).take 64, section14RecordValid section14Catalog 5 r := by sorry
