-- Prove2me | Theorems.hex_0b.hex_47.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__sA_5b655503eae4
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__sA_5b655503eae4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:31:01.89568+00:00
-- url     : https://prove2.me/theorems/0b47b422-4356-5494-9dd8-7f5fe5fae48f
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Lap Lem K s  s A 5b655503eae4: P2 M Reciprocity Theory Chart Restriction DS Lap Lem K s  s A 5b655503eae4
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Lap Lem K s  s A 5b655503eae4 construction uses the P2 M Reciprocity Theory Chart Restriction DS Lap Lem K s  s A 5b655503eae4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/SACommSES.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/SACommSES.lean#L22-L29

import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
import Definitions.hex_bc.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestWeightLiftLemmas
import Definitions.hex_ec.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SACommSES
import Theorems.hex_eb.hex_9b.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_s__sA_56aee1ca0e0e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]

theorem P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__sA_5b655503eae4 (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (V : Submodule ℂ M)
    (hV : IsKStableSub ε E V) (EM : Fin n → Fin n → Module.End ℂ MM) (hEM : IsGlRep EM) (φ : MM)
    (ν Λ : Fin n → ℝ) (hφ : ∀ a, EM a a φ = ((ν a : ℝ) : ℂ) • φ) (ℓ : V →ₗ[ℂ] ℂ)
    (hℓ : ∀ (a : Fin n) (v w : V), (w : M) = E a a v → ℓ w = ((Λ a : ℝ) : ℂ) * ℓ v) (a : Fin n)
    (x : KS (n := n) V) :
    sθ V EM φ ℓ (sA ε E V hV a a x) =
      tensV EM a a (sθ V EM φ ℓ x) + ((Λ a - ν a : ℝ) : ℂ) • sθ V EM φ ℓ x := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«Lap».«LemK».«sθ_sA» := P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__sA_5b655503eae4
