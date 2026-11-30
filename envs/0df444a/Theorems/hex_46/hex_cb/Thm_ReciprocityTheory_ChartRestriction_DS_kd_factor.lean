-- Prove2me | Theorems.hex_46.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_kd_factor
-- name    : ReciprocityTheory.ChartRestriction.DS.kd_factor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:30:44.498703+00:00
-- url     : https://prove2.me/theorems/46cb1101-e3eb-5fe3-9511-e0bfc6431021
-- title:
--   DS: kd factor
-- statement:
--   The DS construction uses the kd factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/KdMeasImageProd.lean#L23-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/KdMeasImageProd.lean#L23-L45

import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_eb.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensB
import Definitions.hex_0e.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensC
import Definitions.hex_60.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KdMeasImageProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.kd_factor {N : ℕ} (μ : Measure (UNgrp N)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (η : ℝ)
    (hη : 0 < η) : ∃ r > 0, Set.InjOn (kdF N) (Metric.ball 0 r) ∧
      ∀ A ⊆ Metric.ball (0 : UCo N) r, MeasurableSet A →
        (μ.map kdTM) (kdF N '' A) ≤ ENNReal.ofReal ((1 + η) / volU N) * volume A ∧
          ENNReal.ofReal ((1 - η) / volU N) * volume A ≤ (μ.map kdTM) (kdF N '' A) := by sorry
