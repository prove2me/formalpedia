-- Prove2me | Theorems.hex_1a.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_mem_eigenTensorSpace_gen_iff
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.mem_eigenTensorSpace_gen_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:25:37.588639+00:00
-- url     : https://prove2.me/theorems/1a8d5a08-bfe2-4a4c-9fcb-a27415a4aa71
-- title:
--   Lem K: mem eigen Tensor Space gen iff
-- statement:
--   The Lem K construction uses the mem eigen Tensor Space gen iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L117-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/ProdShiftEqAevalProd.lean#L117-L119

import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Definitions.hex_eb.hex_35.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEqAevalProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
  {V : Submodule ℂ M}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.mem_eigenTensorSpace_gen_iff {θ : ℝ} {f : Fin n → M} :
    f ∈ Xs (eeV E) (genSub E V) θ ↔ (∀ c, f c ∈ genSub E V) ∧ eeV E f = ((θ : ℝ) : ℂ) • f := by sorry
