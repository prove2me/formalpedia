-- Prove2me | Theorems.hex_17.hex_48.Thm_Freiman_workReverse20260919_s0005_records_4000_4032
-- name    : Freiman.workReverse20260919_s0005_records_4000_4032
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T08:03:23.19048+00:00
-- url     : https://prove2.me/theorems/1748b34c-40c5-4de0-9123-0b2e8c684db9
-- title:
--   Freiman.workReverse20260919_s0005_records_4000_4032
-- statement:
--   Each selected original record is checked with an explicit original assignment, exact premise bounds, branch conditions and rectangle. The separately stated numerical witness hypothesis supplies precisely the missing numerical conjunct. All records in the indicated filtered catalogue slice are included.
--
--   (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 4000).take 32, section14RecordValid section14Catalog 5 r
-- source:
--   Exact disjoint subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.workReverse20260919_s0005_records_4000_4032 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (5 ∈ r.states))).drop 4000).take 32, section14RecordValid section14Catalog 5 r := by sorry
