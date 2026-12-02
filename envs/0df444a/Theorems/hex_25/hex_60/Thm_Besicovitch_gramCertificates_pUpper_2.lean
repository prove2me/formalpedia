-- Prove2me | Theorems.hex_25.hex_60.Thm_Besicovitch_gramCertificates_pUpper_2
-- name    : Besicovitch.gramCertificates_pUpper_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:28.588826+00:00
-- url     : https://prove2.me/theorems/25606690-de2b-5957-82a1-67e205313451
-- title:
--   Besicovitch: gram Certificates p Upper 2
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L331-L332
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L331-L332

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_2 :
    (gramCertificates 2).pUpper = 1 / 2 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_2
