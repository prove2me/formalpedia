-- Prove2me | Theorems.hex_10.hex_d6.Thm_GroundTheory_Automorphic_RightCosetSpace_exists_isWeilMeasure
-- name    : GroundTheory.Automorphic.RightCosetSpace.exists_isWeilMeasure
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:28:15.196697+00:00
-- url     : https://prove2.me/theorems/10d66842-7457-5500-be1e-e31e7ccf270f
-- title:
--   Right Coset Space: exists is Weil Measure
-- statement:
--   The Right Coset Space construction uses the exists is Weil Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean#L181-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaWeil.lean#L181-L184

import Mathlib
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (RightCosetSpace Γ)]

theorem GroundTheory.Automorphic.RightCosetSpace.exists_isWeilMeasure (μ : Measure G) [μ.IsHaarMeasure] (γ : Γ)
    (ν : Measure (Subgroup.centralizer {(γ : G)})) [ν.IsHaarMeasure] :
    ∃ ρ, IsWeilMeasure (Subgroup.centralizer {(γ : G)}) μ ν ρ := by sorry
