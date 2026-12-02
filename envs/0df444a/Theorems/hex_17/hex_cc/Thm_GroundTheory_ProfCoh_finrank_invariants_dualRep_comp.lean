-- Prove2me | Theorems.hex_17.hex_cc.Thm_GroundTheory_ProfCoh_finrank_invariants_dualRep_comp
-- name    : GroundTheory.ProfCoh.finrank_invariants_dualRep_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:48:18.378161+00:00
-- url     : https://prove2.me/theorems/17cc1123-c26a-59d0-91b1-7b738a3c8002
-- title:
--   Prof Coh: finrank invariants dual Rep comp
-- statement:
--   The Prof Coh construction uses the finrank invariants dual Rep comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L310-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/OrbitInvariants.lean#L310-L325

import Mathlib
import Definitions.hex_41.hex_fa.Def_GroundTheory_GlobalFields_HerbrandQuotients_SUnitsPerm
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Representation MulAction
open scoped TensorProduct
universe u
noncomputable section
variable {k G : Type u} [Field k] [Group G] (T M : Rep.{u} k G)
variable (hT : Module.finrank k T = 1)
include hT

theorem GroundTheory.ProfCoh.finrank_invariants_dualRep_comp [Module.Finite k M] (P : Subgroup G) [P.Normal]
    (hN : ∀ (g : P) (n : homRep T M), (homRep T M).ρ g n = n)
    {H : Type*} [Group H] (ψ : H →* G) [Fintype ((QuotientGroup.mk' P).comp ψ).range]
    (hD : (Fintype.card ((QuotientGroup.mk' P).comp ψ).range : k) ≠ 0) :
    Module.finrank k (Representation.invariants ((dualRep T M).ρ.comp ψ)) =
      Module.finrank k (Representation.invariants
        ((quotientRep P (homRep T M) hN).comp ((QuotientGroup.mk' P).comp ψ).range.subtype)) := by sorry
