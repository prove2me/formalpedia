-- Prove2me | Theorems.hex_39.hex_9f.Thm_P2M_GlobalTheory_IntShell_nabs_pow__4ae07cff8011
-- name    : P2M_GlobalTheory_IntShell_nabs_pow__4ae07cff8011
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:34:56.841569+00:00
-- url     : https://prove2.me/theorems/399f9ab3-5ed8-5c4c-8e7f-8a4f95d8d984
-- title:
--   P2 M Global Theory Int Shell nabs pow  4ae07cff8011: P2 M Global Theory Int Shell nabs pow  4ae07cff8011
-- statement:
--   The P2 M Global Theory Int Shell nabs pow  4ae07cff8011 construction uses the P2 M Global Theory Int Shell nabs pow  4ae07cff8011 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralAbsPowIntegersFinite.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralAbsPowIntegersFinite.lean#L11-L12

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAbsPowIntegersFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.IntShell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_IntShell_nabs_pow__4ae07cff8011 (u : kˣ) (m : ℕ) : nabs k (u ^ m) = nabs k u ^ m := by sorry

alias «GlobalTheory».«IntShell».«nabs_pow'» := P2M_GlobalTheory_IntShell_nabs_pow__4ae07cff8011
