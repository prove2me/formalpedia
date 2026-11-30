-- Prove2me | Theorems.hex_1f.hex_ef.Thm_Freiman_workReverse20260919_s0013_records_2656_2688
-- name    : Freiman.workReverse20260919_s0013_records_2656_2688
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T09:21:30.145585+00:00
-- url     : https://prove2.me/theorems/1fefa4ca-a803-4173-beb2-d58afd4ea6fa
-- title:
--   Freiman.workReverse20260919_s0013_records_2656_2688
-- statement:
--   Each selected original record is checked with an explicit original assignment, exact premise bounds, branch conditions and rectangle. The separately stated numerical witness hypothesis supplies precisely the missing numerical conjunct. All records in the indicated filtered catalogue slice are included.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 2656).take 32, section14RecordValid section14Catalog 13 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0013_records_2656_2688 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (13 ∈ r.states))).drop 2656).take 32, section14RecordValid section14Catalog 13 r := by sorry
