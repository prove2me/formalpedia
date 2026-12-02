-- Prove2me | Theorems.hex_23.hex_bf.Thm_TuranStability_Furedi_ncard_comap_le_turanNumber
-- name    : TuranStability.Furedi.ncard_comap_le_turanNumber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:46:38.763071+00:00
-- url     : https://prove2.me/theorems/23bf2e40-19b3-5adc-945e-c75dea872efb
-- title:
--   Furedi: ncard comap le turan Number
-- statement:
--   The Furedi construction uses the ncard comap le turan Number property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L201-L210
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Furedi.lean#L201-L210

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]

theorem TuranStability.Furedi.ncard_comap_le_turanNumber {p : ℕ} (f : V → Fin p) :
    ((⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤ (SimpleGraph.turanGraph (card V) p).edgeFinset.card := by sorry

alias «Furedi».«ncard_comap_le_turanNumber» := TuranStability.Furedi.ncard_comap_le_turanNumber
