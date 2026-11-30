-- Prove2me | solution 1 for GlobalTheory.CrossOrbit.crossTerm_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:07:47.439204+00:00
-- url     : https://prove2.me/submissions/582d0c4a-4fe0-467b-962a-9ca61ada101f

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CrossOrbit
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ]
namespace GlobalTheory.CrossOrbit
theorem _root_.solution (φ : Γ →* MulAut G) (a b : G → ℂ) (S : Finset Γ) (u : Γ) (g : G) :
    crossTerm φ a b S (φ u⁻¹ g) = crossTerm φ a b (u • S) g := by
  unfold crossTerm
  refine Fintype.prod_equiv (Equiv.mulLeft u) _ _ fun t => ?_
  have hm : u * t ∈ u • S ↔ t ∈ S := by rw [← smul_eq_mul]; exact Finset.smul_mem_smul_finset_iff u
  have hφ : ∀ x : G, φ (u * t)⁻¹ x = φ t⁻¹ (φ u⁻¹ x) := fun x => by
    rw [mul_inv_rev, map_mul, MulAut.mul_apply]
  simp only [Equiv.coe_mulLeft, hm, hφ]
end GlobalTheory.CrossOrbit
