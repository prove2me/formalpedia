-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.isClosed_setOf_restrictNormal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:16:12.102567+00:00
-- url     : https://prove2.me/submissions/129fb341-5bf1-4ba4-9ec2-4c88851d5c05

import Mathlib
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Definitions.hex_75.hex_83.Def_GroundTheory_GlobalFields_IdeleGroups_NormOneCompact
import Definitions.hex_85.hex_5e.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Degree
import Definitions.hex_33.hex_15.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalContinuous
import Definitions.hex_23.hex_d9.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield RationalSymbol _root_.GroundTheory.Global.Cyclotomic
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (F : FiniteSubfield) [IsGalois ℚ F.1]
    (t : F.1 ≃ₐ[ℚ] F.1) : IsClosed {g : ℚ̄ ≃ₐ[ℚ] ℚ̄ | g.restrictNormal F.1 = t} := by
  by_cases h : ∃ g₀ : ℚ̄ ≃ₐ[ℚ] ℚ̄, g₀.restrictNormal F.1 = t
  · obtain ⟨g₀, hg₀⟩ := h
    have e : {g : ℚ̄ ≃ₐ[ℚ] ℚ̄ | g.restrictNormal F.1 = t} =
        (fun g ↦ g₀⁻¹ * g) ⁻¹' (F.1.fixingSubgroup : Set (ℚ̄ ≃ₐ[ℚ] ℚ̄)) := by
      ext g
      change g.restrictNormal F.1 = t ↔ g₀⁻¹ * g ∈ F.1.fixingSubgroup
      rw [mem_fixingSubgroup_iff_restrictNormal_eq_one]
      change _ ↔ AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℚ̄) F.1 (g₀⁻¹ * g) = 1
      rw [map_mul, map_inv]
      change _ ↔ (g₀.restrictNormal F.1)⁻¹ * g.restrictNormal F.1 = 1
      rw [hg₀, inv_mul_eq_one, eq_comm]
    rw [e]
    exact F.1.fixingSubgroup_isClosed.preimage (continuous_const.mul continuous_id)
  · push Not at h
    have e : {g : ℚ̄ ≃ₐ[ℚ] ℚ̄ | g.restrictNormal F.1 = t} = ∅ :=
      Set.eq_empty_of_forall_notMem fun g hg ↦ h g hg
    rw [e]
    exact isClosed_empty
end GroundTheory.Global.CyclotomicSymbol
