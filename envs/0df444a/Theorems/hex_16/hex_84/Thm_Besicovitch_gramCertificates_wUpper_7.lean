-- Prove2me | Theorems.hex_16.hex_84.Thm_Besicovitch_gramCertificates_wUpper_7
-- name    : Besicovitch.gramCertificates_wUpper_7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:11.160768+00:00
-- url     : https://prove2.me/theorems/16848fdf-0558-5ce2-85fb-98f53d1f3a8a
-- title:
--   Besicovitch: gram Certificates w Upper 7
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L397-L398
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L397-L398

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_7 :
    (gramCertificates 7).wUpper = 3 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_7
