-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage2.typeProj_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:49:50.158158+00:00
-- url     : https://prove2.me/submissions/ed018770-6337-4b62-883d-d0d59bf044c4

import Definitions.hex_57.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_PassageAtBaseSymmetricLevels
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_44.hex_31.Def_Formalism_LocalToGlobal_GlobalTheory_PassageBaseSymmetricLevels
import Theorems.hex_2b.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_chi_inv_pow_card
import Theorems.hex_9e.hex_b8.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_isIntegral_of_pow_one
import Theorems.hex_fe.hex_93.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage2_typeProj_mulVec
import Theorems.hex_a0.hex_0f.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_ok_smul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage2
open Formalism.L2.Indef Formalism.L2.GlobalTheoryTheory.DivPassage
variable {K : Type} [Field K] {Γ : Type} [Group Γ] [Finite Γ] {n : ℕ}
variable [NumberField K]
namespace Formalism.L2.GlobalTheoryTheory.DivPassage2
theorem _root_.solution (ρ : Γ →* Matrix (Fin n) (Fin n) K) (H : Subgroup Γ) (χ : H →* Kˣ)
    (R : Submodule (𝓞 K) (Fin n → K)) (hR : ∀ g, ∀ x ∈ R, ρ g *ᵥ x ∈ R) :
    ∀ x ∈ R, ((Nat.card H : ℕ) : 𝓞 K) • (typeProj ρ H χ *ᵥ x) ∈ R := by
  intro x hx
  letI : Fintype H := Fintype.ofFinite H
  have hc : (Nat.card H : K) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
  have e : ((Nat.card H : ℕ) : 𝓞 K) • (typeProj ρ H χ *ᵥ x) =
      ∑ h : H, (((χ h)⁻¹ : Kˣ) : K) • (ρ (h : Γ) *ᵥ x) := by
    rw [DivPassage.ok_smul_eq, map_natCast, typeProj_mulVec, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [e]
  refine Submodule.sum_mem _ fun h _ => ?_
  have hi : IsIntegral ℤ (((χ h)⁻¹ : Kˣ) : K) :=
    isIntegral_of_pow_one (Nat.card_pos (α := H)) (chi_inv_pow_card H χ h)
  have e2 : (((χ h)⁻¹ : Kˣ) : K) • (ρ (h : Γ) *ᵥ x) = (IsIntegralClosure.mk' (𝓞 K) _ hi) • (ρ (h : Γ) *ᵥ x) := by
    rw [DivPassage.ok_smul_eq, IsIntegralClosure.algebraMap_mk']
  rw [e2]
  exact R.smul_mem _ (hR _ _ hx)
end Formalism.L2.GlobalTheoryTheory.DivPassage2
