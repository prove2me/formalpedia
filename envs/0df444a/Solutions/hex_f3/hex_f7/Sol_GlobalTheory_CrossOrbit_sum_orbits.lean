-- Prove2me | solution 1 for GlobalTheory.CrossOrbit.sum_orbits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:28.304196+00:00
-- url     : https://prove2.me/submissions/7544357c-2d46-44ec-9faf-3a7c1fc65c95

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_VirtualCharactersMulComapConjIndLinear
import Definitions.hex_4b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVirtualCharacterSemidirectOrbitCrossTerms
import Theorems.hex_5a.hex_fb.Thm_GlobalTheory_CrossOrbit_eq_one_of_smul_eq
import Theorems.hex_db.hex_cf.Thm_GlobalTheory_CrossOrbit_smul_ne_empty_univ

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
theorem _root_.solution (hp : (Nat.card Γ).Prime) (F : Finset Γ → ℂ) :
    ∑ S : Finset Γ, (if S ≠ ∅ ∧ S ≠ Finset.univ then F S else 0) =
      ∑ q : MulAction.orbitRel.Quotient Γ (Finset Γ),
        if q.out ≠ ∅ ∧ q.out ≠ Finset.univ then ∑ u : Γ, F (u • q.out) else 0 := by
  rw [← (MulAction.selfEquivSigmaOrbits Γ (Finset Γ)).symm.sum_comp, Fintype.sum_sigma]
  have key : ∀ q (y : MulAction.orbit Γ (Quotient.out q)), (MulAction.selfEquivSigmaOrbits Γ (Finset Γ)).symm ⟨q, y⟩ = (y : Finset Γ) := fun q y => rfl
  simp only [key]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hP
  · symm
    refine Fintype.sum_bijective (fun u : Γ => (⟨u • q.out, MulAction.mem_orbit _ _⟩ : MulAction.orbit Γ q.out)) ⟨?_, ?_⟩ _ _ ?_
    · intro u v huv
      have h : u • q.out = v • q.out := congrArg Subtype.val huv
      have : (v⁻¹ * u) • q.out = q.out := by rw [mul_smul, h, inv_smul_smul]
      have := eq_one_of_smul_eq hp this hP.1 hP.2
      rw [inv_mul_eq_one] at this; exact this.symm
    · rintro ⟨x, hx⟩
      obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.1 hx
      exact ⟨u, rfl⟩
    · intro u
      rw [if_pos ((smul_ne_empty_univ u).2 hP)]
  · refine Finset.sum_eq_zero fun y _ => ?_
    obtain ⟨y, hy⟩ := y
    obtain ⟨u, rfl⟩ := MulAction.mem_orbit_iff.1 hy
    rw [if_neg]
    rwa [smul_ne_empty_univ u]
end GlobalTheory.CrossOrbit
