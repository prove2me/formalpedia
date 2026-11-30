-- Prove2me | Theorems.hex_04.hex_a6.Thm_GlobalTheory_LocLanglands_TraceCompl_le_one_iff_of_mul_eq_one
-- name    : GlobalTheory.LocLanglands.TraceCompl.le_one_iff_of_mul_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:59:00.647313+00:00
-- url     : https://prove2.me/theorems/04a6e2ee-cd49-525a-8a71-8f98beec2d5e
-- title:
--   Trace Compl: le one iff of mul eq one
-- statement:
--   The Trace Compl construction uses the le one iff of mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalTraceCompletion.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalTraceCompletion.lean#L11-L25

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_ba.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqZeroOfForallLeExp
import Definitions.hex_1a.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalTraceCompletion
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.TraceCompl

theorem GlobalTheory.LocLanglands.TraceCompl.le_one_iff_of_mul_eq_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (hab : a * b = 1)
    (hb : b ≤ 1) : a ≤ 1 ↔ b = 1 := by sorry
