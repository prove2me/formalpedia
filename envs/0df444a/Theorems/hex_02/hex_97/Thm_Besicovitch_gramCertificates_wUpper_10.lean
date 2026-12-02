-- Prove2me | Theorems.hex_02.hex_97.Thm_Besicovitch_gramCertificates_wUpper_10
-- name    : Besicovitch.gramCertificates_wUpper_10
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:06:36.315247+00:00
-- url     : https://prove2.me/theorems/029741c2-0db0-5803-9ca4-a664df8323e9
-- title:
--   Besicovitch: gram Certificates w Upper 10
-- statement:
--   The Besicovitch construction uses the gram Certificates w Upper 10 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L433-L434
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateData.lean#L433-L434

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch

theorem Besicovitch.gramCertificates_wUpper_10 :
    (gramCertificates 10).wUpper = 4 / 5 := by sorry

attribute [defeq] Besicovitch.gramCertificates_wUpper_10
