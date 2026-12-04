-- Prove2me | solution 1 for GroundTheory.Global.CyclotomicSymbol.restrictHom_eq_ideleSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:00:00.122003+00:00
-- url     : https://prove2.me/submissions/4880d1f2-eb45-43f7-b046-976c5b78f354

import Mathlib
import Definitions.hex_2c.hex_a2.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicBase
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_87.hex_11.Def_GroundTheory_GlobalFields_NormResidueSymbol_CyclotomicCompositum
import Theorems.hex_12.hex_bb.Thm_GroundTheory_Global_CyclotomicSymbol_restrictNormal_restrictHom
import Theorems.hex_b9.hex_a6.Thm_GroundTheory_Global_CyclotomicSymbol_ideleSymbol_ideleNorm
import Theorems.hex_1d.hex_a8.Thm_GroundTheory_Global_ideleSymbol_ideleNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleSymbol_ideleNorm



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField IdeleGroup
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.CyclotomicSymbol
open FiniteSubfield
variable (K F : FiniteSubfield)
variable [IsGalois ℚ F.1]
variable [IsMulCommutative (F.1 ≃ₐ[ℚ] F.1)]
namespace GroundTheory.Global.CyclotomicSymbol
theorem _root_.solution (g : K.1.fixingSubgroup) (x : IdeleGroup K.1)
    (h : (g : ℚ̄ ≃ₐ[ℚ] ℚ̄).restrictNormal F.1 = ideleSymbol ℚ F.1 (ideleNorm ℚ K.1 x)) :
    restrictHom (E := compositum K F) g = ideleSymbol K.1 (compositum K F).1 x := by
  obtain ⟨g', hg'⟩ := restrictHom_surjective (F := K) (E := compositum K F)
    (ideleSymbol K.1 (compositum K F).1 x)
  have h' : (g' : ℚ̄ ≃ₐ[ℚ] ℚ̄).restrictNormal F.1 = (g : ℚ̄ ≃ₐ[ℚ] ℚ̄).restrictNormal F.1 := by
    rw [h, ideleSymbol_ideleNorm, ← hg', restrictNormal_restrictHom]
  rw [← hg', eq_comm, MonoidHom.eq_iff, ker_restrictHom, Subgroup.mem_subgroupOf,
    fixingSubgroup_compositum]
  refine ⟨(g⁻¹ * g' : K.1.fixingSubgroup).2, (mem_fixingSubgroup_iff_restrictNormal_eq_one F _).2 ?_⟩
  change AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := ℚ̄) F.1
    ((g : ℚ̄ ≃ₐ[ℚ] ℚ̄)⁻¹ * (g' : ℚ̄ ≃ₐ[ℚ] ℚ̄)) = 1
  rw [map_mul, map_inv]
  change ((g : ℚ̄ ≃ₐ[ℚ] ℚ̄).restrictNormal F.1)⁻¹ * (g' : ℚ̄ ≃ₐ[ℚ] ℚ̄).restrictNormal F.1 = 1
  rw [h', inv_mul_cancel]
end GroundTheory.Global.CyclotomicSymbol
