-- Prove2me | Theorems.hex_38.hex_74.Thm_Besicovitch_gramCertificates_wUpper_13
-- name    : Besicovitch.gramCertificates_wUpper_13
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:54.991198+00:00
-- url     : https://prove2.me/theorems/38744806-5c1c-509a-b9b4-c5dc02d89366
-- title:
--   Besicovitch: gram Certificates w Upper 13
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L469-L470
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L469-L470

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_13 :
    (gramCertificates 13).wUpper = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_13
