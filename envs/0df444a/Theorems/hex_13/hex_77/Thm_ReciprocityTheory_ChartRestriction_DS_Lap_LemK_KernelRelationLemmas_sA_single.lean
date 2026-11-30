-- Prove2me | Theorems.hex_13.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_sA_single
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas.sA_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:06:18.580878+00:00
-- url     : https://prove2.me/theorems/1377ee91-838e-5807-8d4a-a6166dfc3bc2
-- title:
--   Kernel Relation Lemmas: s A single
-- statement:
--   The Kernel Relation Lemmas construction uses the s A single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/LowestWeightLiftLemmas.lean#L74-L83

import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
import Definitions.hex_bc.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestWeightLiftLemmas
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.KernelRelationLemmas.sA_single (a b : Fin n) (w : List (Fin n × Fin n)) (c : Fin n) (v : V) :
    sA ε E V hV a b (Finsupp.single (w, c) v) =
      Bc V c v (adLW a b w) +
      (if h : ε a = ε b then Finsupp.single (w, c) ((E a b).restrict (fun v hv => hV a b h v hv) v) else 0) +
      (if c = b then Finsupp.single (w, a) v else 0) := by sorry
