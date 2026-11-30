-- Prove2me | Theorems.hex_04.hex_b9.Thm_UpperTheory_V_Ws_exists_mem_open_inter_subgroup_of_cosetwise_finiteIndex
-- name    : UpperTheory.V.Ws.exists_mem_open_inter_subgroup_of_cosetwise_finiteIndex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:12:25.528358+00:00
-- url     : https://prove2.me/theorems/04b99614-ae5b-5a51-a27c-406f79b68fde
-- title:
--   Ws: exists mem open inter subgroup of cosetwise finite Index
-- statement:
--   The Ws construction uses the exists mem open inter subgroup of cosetwise finite Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/ExistsMemOpenInterSubgroupOfCosetwiseFiniteIndex.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/StabilizerIndexBounds/ExistsMemOpenInterSubgroupOfCosetwiseFiniteIndex.lean#L7-L21

import Definitions.hex_09.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_UniversalOrdinaryDeterminantRing
import Definitions.hex_6e.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_IsUnitOrIsUnitOfAddOne
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Definitions.hex_a6.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_StabilizerIndexBounds_ExistsMemOpenInterSubgroupOfCosetwiseFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial Matrix UpperTheory.V

theorem UpperTheory.V.Ws.exists_mem_open_inter_subgroup_of_cosetwise_finiteIndex :
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
      (Z : Subgroup G) (P : G → Prop), (∀ V : Subgroup Z, V.FiniteIndex → ∀ σ : Z, ∃ g ∈ V, P (σ * g : Z)) →
      ∀ U : Set G, IsOpen U → (U ∩ (Z : Set G)).Nonempty → ∃ σ ∈ U ∩ (Z : Set G), P σ := by sorry
