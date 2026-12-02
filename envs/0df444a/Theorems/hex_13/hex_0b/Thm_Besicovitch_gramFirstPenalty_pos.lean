-- Prove2me | Theorems.hex_13.hex_0b.Thm_Besicovitch_gramFirstPenalty_pos
-- name    : Besicovitch.gramFirstPenalty_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T10:54:27.243546+00:00
-- url     : https://prove2.me/theorems/130b828e-16b5-5f3d-9ff2-5e947bc0456c
-- title:
--   Besicovitch: gram First Penalty pos
-- statement:
--   The Besicovitch construction uses the gram First Penalty pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateCore.lean#L52-L53
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateCore.lean#L52-L53

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Besicovitch

theorem Besicovitch.gramFirstPenalty_pos : 0 < gramFirstPenalty := by sorry
