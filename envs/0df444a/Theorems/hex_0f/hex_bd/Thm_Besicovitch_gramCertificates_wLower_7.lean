-- Prove2me | Theorems.hex_0f.hex_bd.Thm_Besicovitch_gramCertificates_wLower_7
-- name    : Besicovitch.gramCertificates_wLower_7
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:10.378847+00:00
-- url     : https://prove2.me/theorems/0fbd936a-9b6d-5f5e-9d7a-7128322accc2
-- title:
--   Besicovitch: gram Certificates w Lower 7
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L394-L395
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L394-L395

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_7 :
    (gramCertificates 7).wLower = 1 / 2 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_7
