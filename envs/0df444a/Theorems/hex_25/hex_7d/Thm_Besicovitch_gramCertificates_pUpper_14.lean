-- Prove2me | Theorems.hex_25.hex_7d.Thm_Besicovitch_gramCertificates_pUpper_14
-- name    : Besicovitch.gramCertificates_pUpper_14
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:56.767875+00:00
-- url     : https://prove2.me/theorems/257d7a06-5286-54af-8a57-0aa3df0b1bec
-- title:
--   Besicovitch: gram Certificates p Upper 14
-- statement:
--   The Besicovitch construction uses the gram Certificates p Upper 14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L475-L476
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L475-L476

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_pUpper_14 :
    (gramCertificates 14).pUpper = 7 / 10 := by sorry

attribute [defeq] Besicovitch.gramCertificates_pUpper_14
