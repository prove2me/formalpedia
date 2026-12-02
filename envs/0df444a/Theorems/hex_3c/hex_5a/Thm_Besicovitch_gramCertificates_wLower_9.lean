-- Prove2me | Theorems.hex_3c.hex_5a.Thm_Besicovitch_gramCertificates_wLower_9
-- name    : Besicovitch.gramCertificates_wLower_9
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:24.786877+00:00
-- url     : https://prove2.me/theorems/3c5aaa30-52f4-5b8b-9bb1-297ee38ad858
-- title:
--   Besicovitch: gram Certificates w Lower 9
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L418-L419
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L418-L419

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_9 :
    (gramCertificates 9).wLower = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_9
