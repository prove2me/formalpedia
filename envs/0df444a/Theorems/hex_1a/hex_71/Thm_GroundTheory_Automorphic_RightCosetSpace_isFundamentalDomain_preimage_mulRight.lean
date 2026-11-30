-- Prove2me | Theorems.hex_1a.hex_71.Thm_GroundTheory_Automorphic_RightCosetSpace_isFundamentalDomain_preimage_mulRight
-- name    : GroundTheory.Automorphic.RightCosetSpace.isFundamentalDomain_preimage_mulRight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:12:40.198113+00:00
-- url     : https://prove2.me/theorems/1a7146a0-f046-5b73-9686-c4b9217bdb9d
-- title:
--   Right Coset Space: is Fundamental Domain preimage mul Right
-- statement:
--   The Right Coset Space construction uses the is Fundamental Domain preimage mul Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Unimodular.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/Unimodular.lean#L18-L28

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

theorem GroundTheory.Automorphic.RightCosetSpace.isFundamentalDomain_preimage_mulRight (μ : Measure G) (g : G) :
    IsFundamentalDomain Γ ((· * g) ⁻¹' fundamentalDomain Γ) μ := by sorry
