-- Prove2me | Theorems.hex_34.hex_6c.Thm_Besicovitch_gramCertificates_wUpper_8
-- name    : Besicovitch.gramCertificates_wUpper_8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:21.341281+00:00
-- url     : https://prove2.me/theorems/346c4670-592b-575d-a86e-c0160f881d70
-- title:
--   Besicovitch: gram Certificates w Upper 8
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L409-L410
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L409-L410

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_8 :
    (gramCertificates 8).wUpper = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_8
