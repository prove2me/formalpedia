-- Prove2me | Theorems.hex_0a.hex_d8.Thm_Besicovitch_gramCertificates_wLower_24
-- name    : Besicovitch.gramCertificates_wLower_24
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:08:33.089984+00:00
-- url     : https://prove2.me/theorems/0ad83934-dd92-5f8b-bbd2-722993c26a69
-- title:
--   Besicovitch: gram Certificates w Lower 24
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L598-L599
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L598-L599

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_24 :
    (gramCertificates 24).wLower = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_24
