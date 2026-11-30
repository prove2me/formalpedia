-- Prove2me | Theorems.hex_3a.hex_55.Thm_GroundTheory_Automorphic_RightCosetSpace_compactSpace_centralizerLattice
-- name    : GroundTheory.Automorphic.RightCosetSpace.compactSpace_centralizerLattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:19:07.769962+00:00
-- url     : https://prove2.me/theorems/3a55b2fa-04aa-50c8-a31c-3f91b676c33d
-- title:
--   Right Coset Space: compact Space centralizer Lattice
-- statement:
--   The Right Coset Space construction uses the compact Space centralizer Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean#L65-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TraceFormulaCentralizer.lean#L65-L135

import Mathlib
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Definitions.hex_90.hex_a2.Def_GroundTheory_AutomorphicForms_TraceFormulaCentralizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [LocallyCompactSpace G] (Γ : Subgroup G) [DiscreteTopology Γ]

theorem GroundTheory.Automorphic.RightCosetSpace.compactSpace_centralizerLattice [CompactSpace (RightCosetSpace Γ)] (γ : Γ) :
    CompactSpace (RightCosetSpace (centralizerLattice Γ (γ : G))) := by sorry
