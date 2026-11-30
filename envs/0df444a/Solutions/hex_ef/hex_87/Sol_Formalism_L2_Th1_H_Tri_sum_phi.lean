-- Prove2me | solution 1 for Formalism.L2.Th1.H.Tri.sum_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:05.405553+00:00
-- url     : https://prove2.me/submissions/36a20d6b-f00c-464d-ab5a-6c39ed2a4ea1

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_e3.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_TripleSumEighthOf
import Theorems.hex_0b.hex_c9.Thm_Formalism_L2_Th1_H_Tri_phi_mk
import Theorems.hex_86.hex_00.Thm_Formalism_L2_Th1_H_Tri_tripleSum_eq
import Theorems.hex_12.hex_66.Thm_Formalism_L2_Th1_H_Tri_idx_pairs
import Theorems.hex_10.hex_40.Thm_Formalism_L2_Th1_H_Tri_mk_eq_iff
import Theorems.hex_81.hex_7a.Thm_Formalism_L2_Th1_H_Tri_idx_inj
import Theorems.hex_bc.hex_36.Thm_Formalism_L2_Th1_H_Tri_idx_surj
import Theorems.hex_f8.hex_9f.Thm_Formalism_L2_Th1_F_Ker_mk_eq_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.Tri
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.Th1.H.Tri
theorem _root_.solution {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}
    (h4 : ∀ z ∈ Λ₃, ∀ y ∈ Λ₂, z + y ∈ Λ₁ → ∀ u' ∈ Λ₁ ⊓ Λ₃, ∀ u ∈ Λ₁ ⊓ Λ₂, ∀ t ∈ Λ₂ ⊓ Λ₃,
      psiT H α (z + u' + t) (y + u - t) = psiT H α z y)
    {S₂ S₃ : Finset V} (hS₂ : IsReps Λ₁ Λ₂ S₂) (hS₃ : IsReps Λ₂ Λ₃ S₃) [Fintype (Quo Λ₁ Λ₂ Λ₃)] :
    tripleSum H α Λ₁ S₂ S₃ = ∑ c : Quo Λ₁ Λ₂ Λ₃, phi H α Λ₁ Λ₂ Λ₃ c := by
  rw [tripleSum_eq]
  refine Finset.sum_bij
    (fun q hq => (QuotientAddGroup.mk ⟨q, idx_pairs hS₂ hS₃ hq⟩ : Quo Λ₁ Λ₂ Λ₃))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro p hp q hq h
    exact idx_inj hS₂ hS₃ hp hq ((mk_eq_iff _ _).1 h)
  · intro c _
    induction c using QuotientAddGroup.induction_on with
    | H p =>
      obtain ⟨q, hq, hqp⟩ := idx_surj hS₂ hS₃ p.2
      exact ⟨q, hq, (mk_eq_iff _ _).2 hqp⟩
  · intro q hq
    rw [phi_mk h4]
end Formalism.L2.Th1.H.Tri
