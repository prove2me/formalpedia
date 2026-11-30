-- Prove2me | Theorems.hex_33.hex_84.Thm_Freiman_section14_s0011_records_0032_0096
-- name    : Freiman.section14_s0011_records_0032_0096
-- status  : Proved
-- author  : @tp
-- created : 2026-09-18T12:16:25.044418+00:00
-- url     : https://prove2.me/theorems/3384fe17-a53e-44fd-a8e8-3555f04ecfff
-- title:
--   Freiman.section14_s0011_records_0032_0096
-- statement:
--   Exact auxiliary assertion from Freiman section 14. (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (11 ∈ r.states))).drop 32).take 64, section14RecordValid section14Catalog 11 r
-- source:
--   Exact finite subclaim supporting the original section14StateValid targets in Freiman M7.

import Definitions.hex_91.hex_55.Def_Freiman_section14Data
open Freiman

theorem Freiman.section14_s0011_records_0032_0096 : (∀ a ∈ section14Catalog.assignments, certWitnessValid (section14PairWitness section14Catalog (section14Proof section14Catalog a.proofId) (section14Witness section14Catalog a.witnessId))) → ∀ r ∈ ((section14Catalog.records.filter (fun r => decide (11 ∈ r.states))).drop 32).take 64, section14RecordValid section14Catalog 11 r := by sorry
