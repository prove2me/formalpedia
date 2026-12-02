-- Prove2me | Theorems.hex_11.hex_12.Thm_Besicovitch_gramCertificates_pLower_23
-- name    : Besicovitch.gramCertificates_pLower_23
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:10.165967+00:00
-- url     : https://prove2.me/theorems/11124381-d03a-5406-8811-47dc60c05c25
-- title:
--   Besicovitch: gram Certificates p Lower 23
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L580-L581
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L580-L581

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_23 :
    (gramCertificates 23).pLower = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_23
