-- Prove2me | Theorems.hex_0f.hex_8e.Thm_Besicovitch_gramCertificates_pLower_11
-- name    : Besicovitch.gramCertificates_pLower_11
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:37.424426+00:00
-- url     : https://prove2.me/theorems/0f8e9f71-33f5-5ed1-9060-77b41cee3a59
-- title:
--   Besicovitch: gram Certificates p Lower 11
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L436-L437
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L436-L437

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_11 :
    (gramCertificates 11).pLower = 1 / 2 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_11
