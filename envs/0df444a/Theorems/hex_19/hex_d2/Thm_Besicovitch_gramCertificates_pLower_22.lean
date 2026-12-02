-- Prove2me | Theorems.hex_19.hex_d2.Thm_Besicovitch_gramCertificates_pLower_22
-- name    : Besicovitch.gramCertificates_pLower_22
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:03.588353+00:00
-- url     : https://prove2.me/theorems/19d27c11-dcaf-5727-b525-e1e52e152fa7
-- title:
--   Besicovitch: gram Certificates p Lower 22
-- statement:
--   The Besicovitch construction uses the gram Certificates p Lower 22 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L568-L569
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L568-L569

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pLower_22 :
    (gramCertificates 22).pLower = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pLower_22
