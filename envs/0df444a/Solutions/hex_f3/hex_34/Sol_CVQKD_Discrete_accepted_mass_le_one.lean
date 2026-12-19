-- Prove2me | solution 1 for CVQKD.Discrete.accepted_mass_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:45:19.21857+00:00
-- url     : https://prove2.me/submissions/552521c8-3723-4b7b-895f-8635c2f84dd8

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_fb.hex_33.Def_CVQKD_Discrete_Protocol_Attack
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_27.hex_b5.Def_CVQKD_Discrete_Protocol_Density
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_6f.hex_20.Def_CVQKD_Energy_OpticalDensity
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_1f.hex_fe.Thm_CVQKD_Discrete_ScoreTest_measurable_accepted
import Theorems.hex_d1.hex_4e.Thm_CVQKD_Discrete_integrable_prepareMeasure
import Theorems.hex_7b.hex_a7.Thm_CVQKD_Discrete_prepareMeasure_normalized

noncomputable section

/-! Literal counting on discrete words and volume on Bob's complex record. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
open CVQKD.TraceClass CVQKD.Operator CVQKD.Resolution CVQKD.Channels CVQKD.Parallel.SourceReplacement InnerProductSpace
variable {n m : ℕ}
open CVQKD.TraceClass.HermitianTC CVQKD.Energy TopologicalSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (C : Constellation m) (N : BlockChannel n E)
variable [SeparableSpace E]

theorem solution {l : ℕ} (T : ScoreTest n m l) :
    (∑ r, ∫ y, realTrace ((T.accepted r).indicator (prepareMeasure C N r) y)) ≤ 1 := by
  refine le_trans ?_ (prepareMeasure_normalized C N).le
  apply Finset.sum_le_sum
  intro r _
  refine integral_mono (traceCLM.integrable_comp
    ((integrable_prepareMeasure C N r).indicator (T.measurable_accepted r)))
    (traceCLM.integrable_comp (integrable_prepareMeasure C N r)) ?_
  intro y
  change realTrace ((T.accepted r).indicator (prepareMeasure C N r) y) ≤
    realTrace (prepareMeasure C N r y)
  by_cases hy : y ∈ T.accepted r
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, map_zero]
    exact (prepareMeasure_positive C N r y).trace_nonneg
