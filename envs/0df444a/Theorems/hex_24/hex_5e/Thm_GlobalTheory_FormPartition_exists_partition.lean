-- Prove2me | Theorems.hex_24.hex_5e.Thm_GlobalTheory_FormPartition_exists_partition
-- name    : GlobalTheory.FormPartition.exists_partition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:57:46.611168+00:00
-- url     : https://prove2.me/theorems/245e2690-fcba-564f-bcc5-3e5b075b362d
-- title:
--   Form Partition: exists partition
-- statement:
--   The Form Partition construction uses the exists partition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartitionAndAdditivity.lean#L81-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartitionAndAdditivity.lean#L81-L111

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_b0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GluedChartDensityMeasureAddOfCompatibleOn
import Definitions.hex_f8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityPullbackEqNormSqDetMul
import Definitions.hex_69.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMeasUnivNeTopOfCompact
import Definitions.hex_f9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormMul
import Definitions.hex_72.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSmoothPartitionUnityHolAtlas
import Definitions.hex_7f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernPartOverProperClosedEqZero
import Definitions.hex_f7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartitionAndAdditivity
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_23.hex_15.Thm_GlobalTheory_PeriodicPartition_exists_partition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ENNReal ContDiff
open GlobalTheory.CxForm GlobalTheory.ChartGlue GlobalTheory.LineForm
open GlobalTheory GlobalTheory.FormPartition
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)

theorem GlobalTheory.FormPartition.exists_partition [CompactSpace M] [T2Space M] {κ : Type*} (U : κ → Set M) (hU : ∀ a, IsOpen (U a))
    (hc : ∀ y, ∃ a, y ∈ U a) :
    ∃ (N : ℕ) (a : Fin N → κ) (c : Fin N → A.ι) (χ : Fin N → M → ℝ), (∀ j, A.SmoothOn univ fun y => (χ j y : ℂ)) ∧
      (∀ j y, 0 ≤ χ j y) ∧ (∀ y, ∑ j, χ j y = 1) ∧
      ∀ j, IsCompact (tsupport (χ j)) ∧ tsupport (χ j) ⊆ U (a j) ∧ tsupport (χ j) ⊆ (A.e (c j)).source := by sorry
