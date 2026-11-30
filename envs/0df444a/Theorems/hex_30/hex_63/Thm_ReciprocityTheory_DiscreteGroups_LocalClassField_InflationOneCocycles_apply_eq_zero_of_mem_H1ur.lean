-- Prove2me | Theorems.hex_30.hex_63.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_InflationOneCocycles_apply_eq_zero_of_mem_H1ur
-- name    : ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles.apply_eq_zero_of_mem_H1ur
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:25:54.388732+00:00
-- url     : https://prove2.me/theorems/3063753d-7329-59b9-b672-b6513c642cae
-- title:
--   Inflation One Cocycles: apply eq zero of mem H1ur
-- statement:
--   The Inflation One Cocycles construction uses the apply eq zero of mem H1ur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnramA.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ClassFieldTheory/LocalClassField/UnramA.lean#L50-L56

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

theorem ReciprocityTheory.DiscreteGroups.LocalClassField.InflationOneCocycles.apply_eq_zero_of_mem_H1ur (hN : ∀ σ ∈ N, ∀ m, rho σ m = m) (c : Z1 rho)
    (hc : (Submodule.Quotient.mk c : H1 rho) ∈ H1ur rho N) (σ : G) (hσ : σ ∈ N) : c.1 σ = 0 := by sorry
