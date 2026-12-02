-- Prove2me | Theorems.hex_40.hex_0b.Thm_Besicovitch_gramCertificates_wUpper_18
-- name    : Besicovitch.gramCertificates_wUpper_18
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:30.637757+00:00
-- url     : https://prove2.me/theorems/400bd663-0735-59d7-b9fc-6e8ac157b1c8
-- title:
--   Besicovitch: gram Certificates w Upper 18
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L529-L530
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L529-L530

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_18 :
    (gramCertificates 18).wUpper = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_18
