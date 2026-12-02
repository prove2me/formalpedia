-- Prove2me | Theorems.hex_23.hex_be.Thm_Besicovitch_gramCertificates_pLower_9
-- name    : Besicovitch.gramCertificates_pLower_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:22.467627+00:00
-- url     : https://prove2.me/theorems/23be4bb0-53f7-55de-ba03-ebcf07bca763
-- title:
--   Besicovitch: gram Certificates p Lower 9
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L412-L413
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L412-L413

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_9 :
    (gramCertificates 9).pLower = 1 / 2 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_9
