-- Prove2me | Theorems.hex_48.hex_81.Thm_Besicovitch_gramCertificates_wUpper_5
-- name    : Besicovitch.gramCertificates_wUpper_5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:01.803471+00:00
-- url     : https://prove2.me/theorems/488106a3-d172-5012-9f27-e05d66d022bb
-- title:
--   Besicovitch: gram Certificates w Upper 5
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L373-L374
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L373-L374

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_5 :
    (gramCertificates 5).wUpper = 9 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_5
