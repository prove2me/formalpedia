-- Prove2me | solution 1 for GlobalTheory.T.finite_orbit_orthogonal_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:59:32.710821+00:00
-- url     : https://prove2.me/submissions/7fe999f1-c0b7-41d4-b730-9df676ca3a1a

import Mathlib
import Definitions.hex_78.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrbitOrthogonalComplement
import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_b4.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrbitOrthogonalComplementStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_dd.hex_04.Thm_GlobalTheory_orbit_average_fixed_same_pairing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] (ρ : G →* Module.End ℂ V)
    (B : V → V → ℂ) (D : Submodule ℂ V),
    (∀ g, ∀ x ∈ D, ρ g x ∈ D) →
    (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, B (x + y) z = B x z + B y z) →
    (∀ c : ℂ, ∀ x ∈ D, ∀ y ∈ D, B (c • x) y = c * B x y) →
    (∀ g, ∀ x ∈ D, ∀ y ∈ D, B (ρ g x) (ρ g y) = B x y) →
    ∀ (K : Subgroup G), ∀ y ∈ D, {x | ∃ k ∈ K, ρ k y = x}.Finite →
    ∃ e ∈ Submodule.span ℂ {x | ∃ k ∈ K, ρ k y = x}, (∀ k ∈ K, ρ k e = e) ∧
      ∀ v ∈ D, (∀ k ∈ K, ρ k v = v) → B e v = B y v := by
  first | exact @GlobalTheory.orbit_average_fixed_same_pairing | exact GlobalTheory.orbit_average_fixed_same_pairing | (intros; apply GlobalTheory.orbit_average_fixed_same_pairing <;> assumption)
end _root_.GlobalTheory.T
