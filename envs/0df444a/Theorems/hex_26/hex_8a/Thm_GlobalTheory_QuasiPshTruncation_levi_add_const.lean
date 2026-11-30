-- Prove2me | Theorems.hex_26.hex_8a.Thm_GlobalTheory_QuasiPshTruncation_levi_add_const
-- name    : GlobalTheory.QuasiPshTruncation.levi_add_const
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:48:43.296649+00:00
-- url     : https://prove2.me/theorems/268a82d9-a480-4146-b43e-9fb694f241dc
-- title:
--   Quasi Psh Truncation: levi add const
-- statement:
--   The Quasi Psh Truncation construction uses the levi add const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshExtensionOffClosedSet.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PshExtensionOffClosedSet.lean#L18-L22

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.QuasiPshTruncation
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Filter Topology
open scoped ContDiff
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem GlobalTheory.QuasiPshTruncation.levi_add_const (f : (ι → ℂ) → ℝ) (k : ℝ) (z w : ι → ℂ) :
    levi (fun y => f y + k) z w = levi f z w := by sorry
