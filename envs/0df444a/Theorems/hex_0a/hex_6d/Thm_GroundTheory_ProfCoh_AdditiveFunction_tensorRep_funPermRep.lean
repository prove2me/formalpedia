-- Prove2me | Theorems.hex_0a.hex_6d.Thm_GroundTheory_ProfCoh_AdditiveFunction_tensorRep_funPermRep
-- name    : GroundTheory.ProfCoh.AdditiveFunction.tensorRep_funPermRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T15:56:30.534994+00:00
-- url     : https://prove2.me/theorems/0a6d0118-0a27-5d2a-9477-4e0fd6a85fcf
-- title:
--   Additive Function: tensor Rep fun Perm Rep
-- statement:
--   The Additive Function construction uses the tensor Rep fun Perm Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ToFunEqZeroOfForallIsCyclic.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalEulerCharacteristic/ToFunEqZeroOfForallIsCyclic.lean#L60-L68

import Mathlib
import Definitions.hex_5d.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Additive
import Definitions.hex_9d.hex_09.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ArtinDefs
import Definitions.hex_f7.hex_5d.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ArtinCount
import Definitions.hex_1e.hex_f7.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_PermLattice
import Definitions.hex_ae.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_OrbitInvariants
import Definitions.hex_15.hex_1b.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_ToFunEqZeroOfForallIsCyclic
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
open MulAction Representation
open scoped TensorProduct
universe u
attribute [local instance] QuotientGroup.subsingleton_quotient_top
open GroundTheory.ProfCoh.AdditiveFunction
variable {l : ℕ} {Γ : Type u} [Group Γ] (d : AdditiveFunction.{u} l Γ)

theorem GroundTheory.ProfCoh.AdditiveFunction.tensorRep_funPermRep [Fact l.Prime] {N : Type u} [AddCommGroup N] [Module (ZMod l) N]
    [Finite N] (σ : Representation (ZMod l) Γ N) (Y : Type u) [MulAction Γ Y] [Finite Y] :
    (d.tensorRep σ).toFun (Y → ZMod l) (GroundTheory.Global.funPermRep (ZMod l) Γ Y) =
      d.toFun (Y → N) (funRep Y σ) := by sorry
