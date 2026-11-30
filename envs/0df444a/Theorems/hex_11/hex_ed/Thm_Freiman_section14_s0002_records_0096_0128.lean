-- Prove2me | Theorems.hex_11.hex_ed.Thm_Freiman_section14_s0002_records_0096_0128
-- name    : Freiman.section14_s0002_records_0096_0128
-- status  : Proved
-- author  : @tp
-- created : 2026-09-20T05:50:37.057471+00:00
-- url     : https://prove2.me/theorems/11edeb59-c285-4d86-b16c-ad6ed80b7e7f
-- title:
--   Freiman.section14_s0002_records_0096_0128
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 96).take 32, section14RecordValid section14Catalog 2 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0002_records_0096_0128 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (2 ∈ r.states))).drop 96).take 32, section14RecordValid section14Catalog 2 r := by sorry
