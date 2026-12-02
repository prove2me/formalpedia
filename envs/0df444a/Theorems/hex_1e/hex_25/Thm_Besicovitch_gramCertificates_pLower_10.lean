-- Prove2me | Theorems.hex_1e.hex_25.Thm_Besicovitch_gramCertificates_pLower_10
-- name    : Besicovitch.gramCertificates_pLower_10
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:26.896824+00:00
-- url     : https://prove2.me/theorems/1e25a4f9-9795-5f0c-9fb4-6916adc50fcc
-- title:
--   Besicovitch: gram Certificates p Lower 10
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L424-L425
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L424-L425

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_10 :
    (gramCertificates 10).pLower = 1 / 2 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_10
