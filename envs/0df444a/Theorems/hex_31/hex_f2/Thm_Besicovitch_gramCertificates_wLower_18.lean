-- Prove2me | Theorems.hex_31.hex_f2.Thm_Besicovitch_gramCertificates_wLower_18
-- name    : Besicovitch.gramCertificates_wLower_18
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:07:29.752822+00:00
-- url     : https://prove2.me/theorems/31f29c1b-92d9-545c-b765-3a16afb0fa4f
-- title:
--   Besicovitch: gram Certificates w Lower 18
-- statement:
--   The Besicovitch construction uses the gram Certificates w Lower 18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L526-L527
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L526-L527

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wLower_18 :
    (gramCertificates 18).wLower = 3 / 4 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wLower_18
