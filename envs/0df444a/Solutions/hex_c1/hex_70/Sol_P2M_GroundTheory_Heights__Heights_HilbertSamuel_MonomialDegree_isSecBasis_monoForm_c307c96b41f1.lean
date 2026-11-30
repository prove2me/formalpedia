-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_isSecBasis_monoForm_c307c96b41f1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:37.045387+00:00
-- url     : https://prove2.me/submissions/2ea7acb1-98a0-4562-9ffc-557b5f6dbabd

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
import Theorems.hex_bd.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_coordIdeal_comp_eq_bot_8cbe7726d7c8
import Theorems.hex_ea.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_aeval_monoForm_9bf8805f1bc1
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_a2.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_adtEnum_sum
import Theorems.hex_b5.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_aeval_eq_sum_adt
import Theorems.hex_ee.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_aeval_map_intQ
import Theorems.hex_31.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_eq_zero_of_sum_mono
import Theorems.hex_e2.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_monoZ_isHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
variable {Ω : Type} [Field Ω] {D : ℕ}
variable [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
theorem _root_.solution {x : Ix (Fin (D + 1)) → Ω} (hx : coordIdeal ℤ x = ⊥) (n : ℕ) :
    IsSecBasis x n (monoForm D n) := by
  refine ⟨fun i => ⟨_, (monoZ_isHomogeneous (adtEnum_sum D n i)).rename_isHomogeneous, rfl⟩, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro u hu i
    have h0 := eq_zero_of_sum_mono (coordIdeal_comp_eq_bot hx) u
      (by simpa only [aeval_monoForm, zsmul_eq_mul] using hu)
    exact congrFun h0 i
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_map.mpr ⟨rename (blockEquiv D) (monoZ (adtEnum D n i)),
        (mem_homogeneousSubmodule _ _).mpr (monoZ_isHomogeneous (adtEnum_sum D n i)).rename_isHomogeneous,
        by simp only [AlgHom.toLinearMap_apply, monoForm, aeval_map_intQ]⟩
    · rintro _ ⟨f, hf, rfl⟩
      have hf' : f.IsHomogeneous n := (mem_homogeneousSubmodule _ _).mp hf
      have hg : (rename (blockEquiv D).symm f).IsHomogeneous n := hf'.rename_isHomogeneous
      have hfx : (aeval x : MvPolynomial (Ix (Fin (D + 1))) ℤ →ₐ[ℤ] Ω).toLinearMap f =
          aeval (x ∘ blockEquiv D) (rename (blockEquiv D).symm f) := by
        rw [AlgHom.toLinearMap_apply, aeval_rename]
        congr 1
      rw [hfx, aeval_eq_sum_adt _ hg]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hai : adtEnum D n ((Finset.Nat.antidiagonalTuple (D + 1) n).equivFin ⟨a, ha⟩) = a := by
        simp [adtEnum]
      rw [← zsmul_eq_mul, ← hai, ← aeval_monoForm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
end GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
