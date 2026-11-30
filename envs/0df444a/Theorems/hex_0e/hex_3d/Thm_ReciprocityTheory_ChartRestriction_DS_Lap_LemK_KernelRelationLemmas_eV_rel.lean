-- Prove2me | Theorems.hex_0e.hex_3d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_eV_rel
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas.eV_rel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:39:16.230541+00:00
-- url     : https://prove2.me/theorems/0e3d2fb7-91c0-503f-ab55-728a1ab6b481
-- title:
--   Kernel Relation Lemmas: e V rel
-- statement:
--   The Kernel Relation Lemmas construction uses the e V rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L381-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L381-L395

import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
import Definitions.hex_bc.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestWeightLiftLemmas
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
variable (V : Submodule ℂ M)
variable (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (hV : IsKStableSub ε E V)

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas.eV_rel (hE : IsGlRep E) (a b c d : Fin n) (hab : ε a = ε b) (hcd : ε c = ε d) :
    eV V ε E hV a b * eV V ε E hV c d - eV V ε E hV c d * eV V ε E hV a b =
      (if b = c then eV V ε E hV a d else 0) - (if d = a then eV V ε E hV c b else 0) := by sorry
