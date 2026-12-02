-- Prove2me | Theorems.hex_1b.hex_73.Thm_Besicovitch_gramCertificates_pLower_2
-- name    : Besicovitch.gramCertificates_pLower_2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:05:28.635888+00:00
-- url     : https://prove2.me/theorems/1b73d698-33a8-54b5-a597-48ca9ee3985e
-- title:
--   Besicovitch: gram Certificates p Lower 2
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L328-L329
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L328-L329

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_2 :
    (gramCertificates 2).pLower = 967 / 2500 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_2
