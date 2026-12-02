-- Prove2me | Theorems.hex_00.hex_4e.Thm_Besicovitch_gramCertificates_pUpper_13
-- name    : Besicovitch.gramCertificates_pUpper_13
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:53.811877+00:00
-- url     : https://prove2.me/theorems/004e5e29-3eda-51b5-92e2-3dcb1e5ea4fe
-- title:
--   Besicovitch: gram Certificates p Upper 13
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L463-L464
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L463-L464

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_13 :
    (gramCertificates 13).pUpper = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_13
