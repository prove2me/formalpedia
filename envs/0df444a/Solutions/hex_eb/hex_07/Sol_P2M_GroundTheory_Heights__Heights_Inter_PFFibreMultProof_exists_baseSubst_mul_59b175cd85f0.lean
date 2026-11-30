-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PFFibreMultProof_exists_baseSubst_mul_59b175cd85f0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T04:52:09.152887+00:00
-- url     : https://prove2.me/submissions/7c97c0ab-1fb9-4bc9-abbb-7f81f24b54f0

import Mathlib
import Definitions.hex_79.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFFibreSum
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_66.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPFFibreMult
import Theorems.hex_a4.hex_35.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFFibreMultProof_baseSubst_rename_49ffc4fb7581
import Theorems.hex_13.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFFibreMultProof_baseSubst_X_fib_ec4df8f3baf0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.PFFibreMultProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
  {κ : K → K'} {v : (Σ k, ι k) → (Σ k', ι' k')} {P' : Ideal (MRing ι')}
omit [Fintype K'] [∀ k, Fintype (ι' k)]
namespace GroundTheory.Heights₂.Heights.Inter.PFFibreMultProof
theorem _root_.solution (hv : IsBlockMap κ v) (G : GenFibre v P') (g : MRingOver G.Φ (fibreIdx ι' κ)) :
    ∃ (t : MRing ι) (f : MRing ι'), aeval G.x t ≠ 0 ∧ baseSubst κ G (rename v t) * g = baseSubst κ G f := by
  induction g using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨f, t, ht, rfl⟩ := G.gen c
    refine ⟨t, rename v f, ht, ?_⟩
    rw [baseSubst_rename hv, baseSubst_rename hv, ← C_mul]
    congr 1
    field_simp
  | add g₁ g₂ h₁ h₂ =>
    obtain ⟨t₁, f₁, ht₁, e₁⟩ := h₁
    obtain ⟨t₂, f₂, ht₂, e₂⟩ := h₂
    refine ⟨t₁ * t₂, f₁ * rename v t₂ + rename v t₁ * f₂, by rw [map_mul]; exact mul_ne_zero ht₁ ht₂, ?_⟩
    rw [map_mul, map_mul, map_add, map_mul, map_mul, ← e₁, ← e₂]
    ring
  | mul_X g q h =>
    obtain ⟨t, f, ht, e⟩ := h
    refine ⟨t, f * X ⟨q.1.1, q.2⟩, ht, ?_⟩
    rw [map_mul, ← e, baseSubst_X_fib]
    ring
end GroundTheory.Heights₂.Heights.Inter.PFFibreMultProof
