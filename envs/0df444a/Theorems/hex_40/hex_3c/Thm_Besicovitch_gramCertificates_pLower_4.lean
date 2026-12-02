-- Prove2me | Theorems.hex_40.hex_3c.Thm_Besicovitch_gramCertificates_pLower_4
-- name    : Besicovitch.gramCertificates_pLower_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:44.948925+00:00
-- url     : https://prove2.me/theorems/403cba0d-6cd0-530a-9e96-3f2b93ccff5c
-- title:
--   Besicovitch: gram Certificates p Lower 4
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L352-L353
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L352-L353

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_4 :
    (gramCertificates 4).pLower = 967 / 2500 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_4
