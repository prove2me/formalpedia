-- Prove2me | solution 1 for GroundTheory.ProfCoh.restrictNormalHom_unramifiedLevel_eq_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:16:24.860947+00:00
-- url     : https://prove2.me/submissions/da63cdfe-5d8d-4b08-862b-53317262dd4e

import Mathlib
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_2d.hex_14.Def_GroundTheory_ProfiniteCohomology_CyclicCup
import Definitions.hex_25.hex_56.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ExistsEqNsmulOfProjEqZero
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Theorems.hex_f8.hex_4e.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_ramificationIndex_eq_one
import Theorems.hex_ce.hex_67.Thm_GroundTheory_LocalField_frobenius_apply_of_pow_eq_one
import Theorems.hex_2c.hex_b5.Thm_GroundTheory_LocalField_natCast_card_pow_sub_one_ne_zero
import Theorems.hex_54.hex_05.Thm_GroundTheory_ProfCoh_unramifiedLevel_eq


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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel groupCohomology
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution {σ : Gal(Ω/F)}
    (hσ : unramifiedDegree F Ω σ = Multiplicative.ofAdd 1) (n : ℕ+) :
    AlgEquiv.restrictNormalHom (unramifiedLevel F Ω n) σ = frob F (unramifiedLevel F Ω n) := by
  have hζ := isPrimitiveRoot_unramifiedRoot F Ω n
  have hpow : unramifiedRoot F Ω n ^ (Nat.card 𝓀[F] ^ (n : ℕ) - 1) = 1 := hζ.pow_eq_one
  have hmem : unramifiedRoot F Ω n ∈ unramifiedRoots F Ω := ⟨n, n.ne_zero, hpow⟩
  have h1 : σ (unramifiedRoot F Ω n) = unramifiedRoot F Ω n ^ Nat.card 𝓀[F] := by
    have := (unramifiedDegree_eq_ofAdd_natCast_iff σ 1).1 (by rw [Nat.cast_one]; exact hσ) _ hmem
    rwa [pow_one] at this
  apply AlgEquiv.coe_toAlgHom_injective
  refine IntermediateField.algHom_ext_of_eq_adjoin F
    (show unramifiedLevel F Ω n = IntermediateField.adjoin F {unramifiedRoot F Ω n} from
      unramifiedLevel_eq F Ω n) ?_
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  apply Subtype.ext
  have hζE : (⟨unramifiedRoot F Ω n, mem_adjoin_simple_self F _⟩ : unramifiedLevel F Ω n) ^
      (Nat.card 𝓀[F] ^ (n : ℕ) - 1) = 1 := Subtype.ext hpow
  have h2 := frobenius_apply_of_pow_eq_one (K := F) (L := unramifiedLevel F Ω n)
    (IsUnramified.ramificationIndex_eq_one (K := F) (L := unramifiedLevel F Ω n))
    (natCast_card_pow_sub_one_ne_zero (K := F) n.ne_zero) hζE
  change ((AlgEquiv.restrictNormal σ (unramifiedLevel F Ω n)) ⟨_, _⟩ : Ω) =
    ((frob F (unramifiedLevel F Ω n)) ⟨_, _⟩ : Ω)
  rw [show ((frob F (unramifiedLevel F Ω n)) ⟨unramifiedRoot F Ω n, mem_adjoin_simple_self F _⟩ : Ω) =
    unramifiedRoot F Ω n ^ Nat.card 𝓀[F] from congrArg Subtype.val h2]
  rw [← h1]
  exact AlgEquiv.restrictNormal_commutes σ (unramifiedLevel F Ω n) _
end GroundTheory.ProfCoh
