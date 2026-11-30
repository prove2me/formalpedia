-- Prove2me | Theorems.hex_3a.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_occA_tensWord_mem
-- name    : ReciprocityTheory.ChartRestriction.DS.occA_tensWord_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:09:16.018615+00:00
-- url     : https://prove2.me/theorems/3a6fdb3d-3ff7-526b-acb1-69ec5fddc6a7
-- title:
--   DS: occ A tens Word mem
-- statement:
--   The DS construction uses the occ A tens Word mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/OccATensWordMem.lean#L62-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/OccATensWordMem.lean#L62-L67

import Definitions.hex_82.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefOfEmb
import Definitions.hex_5e.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsSmoothL2OfCasimirEigen
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_c4.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ContinuousUnitaryMatrix
import Definitions.hex_fa.hex_3b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccATensWordMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}

theorem ReciprocityTheory.ChartRestriction.DS.occA_tensWord_mem {V : Submodule ℂ D} (dual : Bool) (w : List (Fin n × Fin n)) :
    ∀ f ∈ tensSub (genSub E V), tensWord dual E w f ∈ tensSub (genSub E V) := by sorry
