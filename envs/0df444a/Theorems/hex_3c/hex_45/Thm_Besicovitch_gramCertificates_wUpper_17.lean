-- Prove2me | Theorems.hex_3c.hex_45.Thm_Besicovitch_gramCertificates_wUpper_17
-- name    : Besicovitch.gramCertificates_wUpper_17
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:22.218154+00:00
-- url     : https://prove2.me/theorems/3c454622-7272-5eb9-8e24-5c2cad9de374
-- title:
--   Besicovitch: gram Certificates w Upper 17
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 17 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L517-L518
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L517-L518

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_17 :
    (gramCertificates 17).wUpper = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_17
