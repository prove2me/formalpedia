-- Prove2me | Theorems.hex_2b.hex_3f.Thm_Besicovitch_gramCertificates_pLower_27
-- name    : Besicovitch.gramCertificates_pLower_27
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:53.038986+00:00
-- url     : https://prove2.me/theorems/2b3f3ce3-4269-59c7-9852-ff19397631fc
-- title:
--   Besicovitch: gram Certificates p Lower 27
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 27 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L628-L629
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L628-L629

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_27 :
    (gramCertificates 27).pLower = 3 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_27
