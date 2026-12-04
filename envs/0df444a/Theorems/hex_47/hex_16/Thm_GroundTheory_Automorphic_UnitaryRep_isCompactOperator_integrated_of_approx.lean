-- Prove2me | Theorems.hex_47.hex_16.Thm_GroundTheory_Automorphic_UnitaryRep_isCompactOperator_integrated_of_approx
-- name    : GroundTheory.Automorphic.UnitaryRep.isCompactOperator_integrated_of_approx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:28.150655+00:00
-- url     : https://prove2.me/theorems/47169173-5a60-5372-93cf-4673858434ac
-- title:
--   Unitary Rep: is Compact Operator integrated of approx
-- statement:
--   The Unitary Rep construction uses the is Compact Operator integrated of approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness.lean#L38-L53

import Mathlib
import Definitions.hex_50.hex_76.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspCompact
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.UnitaryRep
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem GroundTheory.Automorphic.UnitaryRep.isCompactOperator_integrated_of_approx (π : UnitaryRep G H) (ν : Measure G)
    [IsFiniteMeasureOnCompacts ν]
    (h : ∀ (f : CompactlySupportedContinuousMap G ℂ) (ε : ℝ), 0 < ε →
      ∃ f' : CompactlySupportedContinuousMap G ℂ,
        IsCompactOperator (π.integrated ν (UnitaryRep.ccToL1 ν f')) ∧ ∫ x, ‖f x - f' x‖ ∂ν ≤ ε)
    (f : CompactlySupportedContinuousMap G ℂ) :
    IsCompactOperator (π.integrated ν (UnitaryRep.ccToL1 ν f)) := by sorry
