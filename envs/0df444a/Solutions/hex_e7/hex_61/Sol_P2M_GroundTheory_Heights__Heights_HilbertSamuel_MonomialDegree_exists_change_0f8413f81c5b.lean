-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_exists_change_0f8413f81c5b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:54:34.009136+00:00
-- url     : https://prove2.me/submissions/926f8073-ff1c-45ba-a51b-a42b573591b7

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
import Theorems.hex_93.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_eq_of_aeval_eq_3a33eecb2078
import Theorems.hex_c1.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_isSecBasis_monoForm_c307c96b41f1
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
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
import Theorems.hex_ee.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_aeval_map_intQ
import Theorems.hex_e2.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_monoZ_isHomogeneous
import Theorems.hex_db.hex_18.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_secFun_map_intQ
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
theorem _root_.solution {x : Ix (Fin (D + 1)) → Ω} (hx : coordIdeal ℤ x = ⊥) {n : ℕ}
    {b' : Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card → MvPolynomial (Ix (Fin (D + 1))) ℚ}
    (hb' : IsSecBasis x n b') :
    ∃ A : Matrix (Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card)
        (Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card) ℤ,
      (∀ k z, secFun (b' k) z = ∑ l, (A k l : ℂ) * secFun (monoForm D n l) z) ∧ A.det ^ 2 = 1 := by
  have hM := isSecBasis_monoForm hx n
  have hA : ∀ k, ∃ c : Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card → ℤ,
      ∑ l, c l • aeval x (monoForm D n l) = aeval x (b' k) := fun k =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (by rw [hM.2.2, ← hb'.2.2]; exact Submodule.subset_span ⟨k, rfl⟩)
  have hB : ∀ l, ∃ c : Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card → ℤ,
      ∑ m, c m • aeval x (b' m) = aeval x (monoForm D n l) := fun l =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (by rw [hb'.2.2, ← hM.2.2]; exact Submodule.subset_span ⟨l, rfl⟩)
  choose A hA using hA
  choose B hB using hB
  refine ⟨Matrix.of A, fun k z => ?_, ?_⟩
  · obtain ⟨f', hf', hbf'⟩ := hb'.1 k
    have heq : f' = ∑ l, C (A k l) * rename (blockEquiv D) (monoZ (adtEnum D n l)) := by
      refine eq_of_aeval_eq hx hf' (IsHomogeneous.sum _ _ _ fun l _ => ?_) ?_
      · simpa using (isHomogeneous_C _ (A k l)).mul (monoZ_isHomogeneous (adtEnum_sum D n l)).rename_isHomogeneous
      · calc aeval x f' = aeval x (b' k) := by rw [hbf', aeval_map_intQ]
          _ = ∑ l, A k l • aeval x (monoForm D n l) := (hA k).symm
          _ = _ := by
            simp only [map_sum, map_mul, map_intCast, eq_intCast, zsmul_eq_mul, monoForm,
              aeval_map_intQ]
    rw [hbf', secFun_map_intQ, heq]
    simp only [monoForm, secFun_map_intQ, Matrix.of_apply, map_sum, map_mul, map_intCast, eq_intCast]
  · have hAB : Matrix.of A * Matrix.of B = 1 := by
      ext k m
      have h1 : ∑ m, (Matrix.of A * Matrix.of B) k m • aeval x (b' m) = aeval x (b' k) := by
        simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_smul, mul_smul]
        rw [Finset.sum_comm]
        simp only [← Finset.smul_sum, hB]
        exact hA k
      have h2 : ∑ m, (1 : Matrix (Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card)
          (Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card) ℤ) k m • aeval x (b' m) = aeval x (b' k) := by
        simp [Matrix.one_apply]
      have hli := Fintype.linearIndependent_iff.mp hb'.2.1
        (fun m => (Matrix.of A * Matrix.of B) k m - (1 : Matrix _ _ ℤ) k m)
        (by simp only [sub_smul, Finset.sum_sub_distrib, h1, h2, sub_self]) m
      exact sub_eq_zero.mp hli
    have hd := congrArg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one] at hd
    exact Int.isUnit_sq (isUnit_iff_exists_inv.mpr ⟨_, hd⟩)
end GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
