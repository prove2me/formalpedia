-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.exists_isEllipticFunction_ellEval_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:59:01.285711+00:00
-- url     : https://prove2.me/submissions/cf406ac0-c706-4798-9dad-e8b4ccc18934

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
import Theorems.hex_a4.hex_14.Thm_GroundTheory_Global_Elliptic_ellEval_genX
import Theorems.hex_49.hex_55.Thm_GroundTheory_Global_Elliptic_ellEval_genY
import Theorems.hex_a9.hex_cf.Thm_GroundTheory_Global_Elliptic_isEllipticFunction_derivWeierstrassP_half
import Theorems.hex_42.hex_64.Thm_GroundTheory_Arith_Abelian_adjoin_genX_genY
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_e3.hex_e3.Thm_GroundTheory_Global_Elliptic_germ_inv
import Theorems.hex_7e.hex_9b.Thm_GroundTheory_Global_Elliptic_isEllipticFunction_weierstrassP
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk



set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L : PeriodPair)
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (a : (weierstrassCurve L).toAffine.FunctionField) :
    ∃ f, IsEllipticFunction L f ∧ ellEval L a = germ f := by
  let S : IntermediateField ℂ (weierstrassCurve L).toAffine.FunctionField :=
    { carrier := {a | ∃ f, IsEllipticFunction L f ∧ ellEval L a = germ f}
      mul_mem' := by
        rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
        refine ⟨f * g, ⟨hf.1.mul hg.1, fun z l hl ↦ ?_⟩, ?_⟩
        · simp only [Pi.mul_apply, hf.2 z l hl, hg.2 z l hl]
        · rw [map_mul, ha, hb, germ_mul hf.1 hg.1]
      one_mem' := ⟨fun _ ↦ 1, ⟨Meromorphic.const 1, fun _ _ _ ↦ rfl⟩, by
        rw [map_one, germ_const, map_one]⟩
      add_mem' := by
        rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
        refine ⟨f + g, ⟨hf.1.add hg.1, fun z l hl ↦ ?_⟩, ?_⟩
        · simp only [Pi.add_apply, hf.2 z l hl, hg.2 z l hl]
        · rw [map_add, ha, hb, germ_add hf.1 hg.1]
      zero_mem' := ⟨fun _ ↦ 0, ⟨Meromorphic.const 0, fun _ _ _ ↦ rfl⟩, by
        rw [map_zero, germ_const, map_zero]⟩
      algebraMap_mem' := fun c ↦ ⟨fun _ ↦ c, ⟨Meromorphic.const c, fun _ _ _ ↦ rfl⟩, by
        rw [AlgHom.commutes, germ_const]⟩
      inv_mem' := by
        rintro a ⟨f, hf, ha⟩
        refine ⟨f⁻¹, ⟨hf.1.inv, fun z l hl ↦ ?_⟩, ?_⟩
        · simp only [Pi.inv_apply, hf.2 z l hl]
        · rw [map_inv₀, ha, germ_inv hf.1] }
  have hX : genX (weierstrassCurve L) ∈ S :=
    ⟨℘[L], isEllipticFunction_weierstrassP (L := L), ellEval_genX L⟩
  have hY : genY (weierstrassCurve L) ∈ S :=
    ⟨_, isEllipticFunction_derivWeierstrassP_half L, ellEval_genY L⟩
  have hle : IntermediateField.adjoin ℂ {genX (weierstrassCurve L), genY (weierstrassCurve L)} ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rcases hx with rfl | rfl
    · exact hX
    · exact hY
  rw [adjoin_genX_genY] at hle
  exact hle IntermediateField.mem_top
end GroundTheory.Global.Elliptic
