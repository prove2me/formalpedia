-- Prove2me | Theorems.hex_42.hex_f0.Thm_GroundTheory_Automorphic_RightCosetSpace_measure_fundamentalDomain_pos_lt_top
-- name    : GroundTheory.Automorphic.RightCosetSpace.measure_fundamentalDomain_pos_lt_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:17:20.182565+00:00
-- url     : https://prove2.me/theorems/42f0b7e9-186a-4b65-8c4e-90caba8527b1
-- title:
--   Right Coset Space: measure fundamental Domain pos lt top
-- statement:
--   The Right Coset Space construction uses the measure fundamental Domain pos lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Unimodular.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Unimodular.lean#L30-L39

import Mathlib
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]

theorem GroundTheory.Automorphic.RightCosetSpace.measure_fundamentalDomain_pos_lt_top (μ : Measure G) [μ.IsHaarMeasure]
    [IsFiniteMeasure (quotientMeasure Γ μ)] :
    0 < μ (fundamentalDomain Γ) ∧ μ (fundamentalDomain Γ) < ⊤ := by sorry
