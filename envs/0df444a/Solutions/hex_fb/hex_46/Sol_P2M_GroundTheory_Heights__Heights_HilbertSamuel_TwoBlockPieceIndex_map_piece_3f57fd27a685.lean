-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_map_piece_3f57fd27a685
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:20:08.58415+00:00
-- url     : https://prove2.me/submissions/a7d994fe-1339-4276-9c8b-54418c298464

import Mathlib
import Definitions.hex_1c.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockPieceIndex
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_30.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NatCardEqPowLength
import Definitions.hex_06.hex_f6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_SectionModuleEqSpanPow
import Definitions.hex_95.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockPieceIndex
import Theorems.hex_71.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockPieceIndex_aeval_i2comp_of_mem_56a13d4a5a9a
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_97.hex_e2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_X__ddfde4c79f12
import Theorems.hex_07.hex_36.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul__08bacea3b256
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_6f.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_i2comp_add
import Theorems.hex_00.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_i2comp_mul_right
import Theorems.hex_6b.hex_38.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_i2comp_self
import Theorems.hex_8f.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_i2comp
import Theorems.hex_4c.hex_3d.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_mem_mHom_iff_eb27d564b98b5c3f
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
theorem _root_.solution [DecidableEq K] (y : (Σ k, ι k) → Ω) {g : MRing ι} {e : K → ℕ} (hg : IsMultiHomog g e)
    (k : K) (m : K → ℕ) :
    ((mCoordIdeal y ⊔ Ideal.span (Set.range fun j : ι k => g * X ⟨k, j⟩)).restrictScalars ℤ ⊓
        mHom ι (m + (e + Pi.single k 1))).map (aeval y).toLinearMap =
      (Submodule.span ℤ (Set.range fun j : ι k => y ⟨k, j⟩) * evPiece y m).map
        (LinearMap.mulLeft ℤ (aeval y g)) := by
  have hgX : ∀ j, IsMultiHomog (g * X ⟨k, j⟩) (e + Pi.single k 1) := fun j =>
    isMultiHomog_mul' hg (isMultiHomog_X' k j)
  apply le_antisymm
  · rintro _ ⟨f, ⟨hfJ, hfH⟩, rfl⟩
    have hf := (mem_mHom_iff _ _).mp hfH
    obtain ⟨p, hp, s, hs, rfl⟩ := Submodule.mem_sup.mp (Submodule.restrictScalars_mem ℤ _ _ |>.mp hfJ)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hs
    have e1 : i2comp (m + (e + Pi.single k 1)) (p + ∑ j, c j * (g * X ⟨k, j⟩)) =
        i2comp (m + (e + Pi.single k 1)) p + ∑ j, i2comp m (c j) * (g * X ⟨k, j⟩) := by
      rw [i2comp_add]
      congr 1
      rw [show i2comp (m + (e + Pi.single k 1)) (∑ j, c j * (g * X ⟨k, j⟩)) =
          ∑ j, i2comp (m + (e + Pi.single k 1)) (c j * (g * X ⟨k, j⟩)) from map_sum (i2compHom _) _ _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [i2comp_mul_right (hgX j), if_pos le_add_self, add_tsub_cancel_right]
    rw [AlgHom.toLinearMap_apply, ← i2comp_self hf, e1, map_add, aeval_i2comp_of_mem y hp, zero_add, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    refine ⟨y ⟨k, j⟩ * aeval y (i2comp m (c j)), Submodule.mul_mem_mul (Submodule.subset_span ⟨j, rfl⟩)
      ⟨_, (mem_mHom_iff _ _).mpr (isMultiHomog_i2comp _ _), rfl⟩, ?_⟩
    simp only [LinearMap.mulLeft_apply, map_mul, aeval_X]
    ring
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    rintro u hu _ ⟨h, hh, rfl⟩
    obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hu
    refine ⟨∑ j, n j • (h * (g * X ⟨k, j⟩)), ⟨?_, ?_⟩, ?_⟩
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact (Submodule.restrictScalars_mem ℤ _ _).mpr
        (Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩)))
    · refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact (mem_mHom_iff _ _).mpr (isMultiHomog_mul' ((mem_mHom_iff _ _).mp hh) (hgX j))
    · simp only [LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, map_sum, map_zsmul,
        map_mul, aeval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [zsmul_eq_mul]
      ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockPieceIndex
