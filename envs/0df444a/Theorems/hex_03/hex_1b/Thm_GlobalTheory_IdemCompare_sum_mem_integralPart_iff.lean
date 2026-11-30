-- Prove2me | Theorems.hex_03.hex_1b.Thm_GlobalTheory_IdemCompare_sum_mem_integralPart_iff
-- name    : GlobalTheory.IdemCompare.sum_mem_integralPart_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:39:49.703803+00:00
-- url     : https://prove2.me/theorems/031bb9e1-dc67-5fe5-853c-9ee0680b1361
-- title:
--   Idem Compare: sum mem integral Part iff
-- statement:
--   The Idem Compare construction uses the sum mem integral Part iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L115-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/IdemEvalAndDualDiffIff.lean#L115-L151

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

theorem GlobalTheory.IdemCompare.sum_mem_integralPart_iff {ι : Type} [Fintype ι] (b : Basis ι ℤ (𝓞 E)) (R : Subring C)
    (x : ι → C) :
    ∑ i, ((b i : 𝓞 E) : E) ⊗ₜ[ℚ] x i ∈ integralPart E R ↔ ∀ i, x i ∈ R := by sorry
