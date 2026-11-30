-- Prove2me | Theorems.hex_43.hex_d4.Thm_GlobalTheory_isClosed_image_of_mem_irreducibleComponents
-- name    : GlobalTheory.isClosed_image_of_mem_irreducibleComponents
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T07:52:11.445081+00:00
-- url     : https://prove2.me/theorems/43d43fea-5af0-48e4-9c5c-ef5412e36b79
-- title:
--   Global Theory: is Closed image of mem irreducible Components
-- statement:
--   The Global Theory construction uses the is Closed image of mem irreducible Components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/RingKrullDimQuotientEqOfMemMinimalPrimes.lean#L485-L489
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/RingKrullDimQuotientEqOfMemMinimalPrimes.lean#L485-L489

import Mathlib
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing
open GlobalTheory
universe u
open AlgebraicGeometry CategoryTheory Topology Limits
variable {O : Type u} [CommRing O] [IsDomain O]
  {Y : Scheme.{u}} [IsIntegral Y] (f : Y ⟶ Spec (.of O)) [LocallyOfFiniteType f] [Flat f]
variable [IsDiscreteValuationRing O]
omit [IsIntegral Y] [LocallyOfFiniteType f] [Flat f]

theorem GlobalTheory.isClosed_image_of_mem_irreducibleComponents {S : Type*} [TopologicalSpace S]
    {i : S → Y} (hi : IsEmbedding i) (hr : Set.range i = f ⁻¹' {closedPoint O})
    {Z : Set S} (hZ : Z ∈ irreducibleComponents S) : IsClosed (i '' Z) := by sorry
