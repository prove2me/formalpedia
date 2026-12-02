-- Prove2me | Theorems.hex_35.hex_c7.Thm_Besicovitch_gramCertificates_wLower_29
-- name    : Besicovitch.gramCertificates_wLower_29
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:09:09.111006+00:00
-- url     : https://prove2.me/theorems/35c72e3d-f68a-51bb-a957-0b32018450ac
-- title:
--   Besicovitch: gram Certificates w Lower 29
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L658-L659
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L658-L659

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_29 :
    (gramCertificates 29).wLower = 13 / 20 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_29
