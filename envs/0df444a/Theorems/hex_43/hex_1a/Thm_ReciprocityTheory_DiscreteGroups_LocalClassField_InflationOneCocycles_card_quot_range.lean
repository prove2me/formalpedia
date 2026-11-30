-- Prove2me | Theorems.hex_43.hex_1a.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_InflationOneCocycles_card_quot_range
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles.card_quot_range
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:12:40.401937+00:00
-- url     : https://prove2.me/theorems/431af52b-7e50-559e-b186-c5b81eea3b7a
-- title:
--   Inflation One Cocycles: card quot range
-- statement:
--   The Inflation One Cocycles construction uses the card quot range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnramA.lean#L80-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnramA.lean#L80-L86

import Mathlib
import Definitions.hex_85.hex_fe.Def_ReciprocityTheory_NeutralLocalFields_Duality
import Definitions.hex_de.hex_b8.Def_ReciprocityTheory_GroupCohomology_LengthKerEqCoker
import Definitions.hex_1b.hex_cd.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_UnramA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.DiscreteGroups ReciprocityTheory.DiscreteGroups.LocalClassField ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles
open _root_.Neutral.B1 ReciprocityTheory.Coh Function
noncomputable section
variable {R : Type} [CommRing R] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  (rho : Representation R G M)
variable {N rho}
variable [CompactSpace (G ⧸ N)] [T2Space (G ⧸ N)] [TotallyDisconnectedSpace (G ⧸ N)] [Finite M]

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles.card_quot_range (u : M →ₗ[R] M) : Nat.card (M ⧸ LinearMap.range u) = Nat.card (LinearMap.ker u) := by sorry
