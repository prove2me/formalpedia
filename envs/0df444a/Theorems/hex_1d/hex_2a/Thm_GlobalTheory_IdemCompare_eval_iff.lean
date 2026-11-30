-- Prove2me | Theorems.hex_1d.hex_2a.Thm_GlobalTheory_IdemCompare_eval_iff
-- name    : GlobalTheory.IdemCompare.eval_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:39:36.843716+00:00
-- url     : https://prove2.me/theorems/1d2a9cf2-bb0c-47bc-a187-27fdd8709251
-- title:
--   Idem Compare: eval iff
-- statement:
--   The Idem Compare construction uses the eval iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L91-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L91-L102

import Mathlib
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_IdemDen
import Definitions.hex_46.hex_cc.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_IntegralPartDecomposition
import Definitions.hex_1a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdemEvalAndDualDiffIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField nonZeroDivisors
open Module UniqueFactorizationMonoid IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.IntegralPartDecomposition
noncomputable section
open GlobalTheory GlobalTheory.IdemCompare
variable {E : Type} [Field E] [NumberField E] {C : Type} [Field C] [CharZero C]
open Classical

theorem GlobalTheory.IdemCompare.eval_iff {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (b : Basis ι ℚ E) (c : Basis κ ℤ (𝓞 E)) (τ : E →+* C) :
    (∀ σ : E →+* C, evAt σ (idemOf b τ) = if σ = τ then 1 else 0) ↔ EvalClaim c τ := by sorry
