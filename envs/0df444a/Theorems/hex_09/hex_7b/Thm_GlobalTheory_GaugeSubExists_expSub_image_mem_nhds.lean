-- Prove2me | Theorems.hex_09.hex_7b.Thm_GlobalTheory_GaugeSubExists_expSub_image_mem_nhds
-- name    : GlobalTheory.GaugeSubExists.expSub_image_mem_nhds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:46:26.780317+00:00
-- url     : https://prove2.me/theorems/097b9f15-0199-584e-b834-8be8aed28adb
-- title:
--   Gauge Sub Exists: exp Sub image mem nhds
-- statement:
--   The Gauge Sub Exists construction uses the exp Sub image mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra.lean#L114-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra.lean#L114-L135

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_5a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRiemannianHaarUnitaryJSubgroupOfAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Filter Topology Metric Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.GaugeSubExists
open GlobalTheory.GaugeConst
variable {n : ℕ}

theorem GlobalTheory.GaugeSubExists.expSub_image_mem_nhds (ε : Fin n → Bool) (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hA : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) {U : Set ↥(A ⊓ lieJ ε)} (hU : U ∈ 𝓝 (0 : ↥(A ⊓ lieJ ε))) :
    expSub ε A hA '' U ∈ 𝓝 (1 : algSub ε A hA) := by sorry
