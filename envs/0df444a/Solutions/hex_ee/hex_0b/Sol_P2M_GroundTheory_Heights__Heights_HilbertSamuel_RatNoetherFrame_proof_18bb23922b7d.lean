-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_proof_18bb23922b7d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:08:32.789173+00:00
-- url     : https://prove2.me/submissions/c12a9120-ee2e-4959-8e1c-55f04531f17b

import Mathlib
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_0b.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodE
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_2e.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatNoetherFrame
import Theorems.hex_5b.hex_98.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_exists_indep_normalization_1a32ed0fad26
import Theorems.hex_fe.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_sum_smul_cone_aadb10890e75
import Theorems.hex_43.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_coneMap_map_int_cd36a13fdae0
import Theorems.hex_66.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_rank_eq_78d6d9be5d6e
import Theorems.hex_6a.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_exists_completion_dd3a7df1c7f5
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
import Theorems.hex_a4.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_qmap_injective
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
theorem _root_.solution : RatNoetherFrame.Statement := by
  intro D Ω _ _ κ _ x hx
  classical
  obtain ⟨r, L, hind, hint⟩ := exists_indep_normalization (k := ℚ) (R := Polynomial Ω)
    (algebraMap ℚ (Polynomial Ω)).injective (fun j : Ix κ => Polynomial.C (x j) * Polynomial.X)
  obtain rfl := rank_eq x D hx L hind hint
  set v : Ix κ → Polynomial Ω := fun j => Polynomial.C (x j) * Polynomial.X with hv
  have hlin : LinearIndependent ℚ L := by
    let φ : (Ix κ → ℚ) →ₗ[ℚ] Polynomial Ω :=
      { toFun := fun c => ∑ t, c t • v t
        map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
    exact LinearIndependent.of_comp φ hind.linearIndependent
  obtain ⟨B, e, he, hB, hBe⟩ := exists_completion L hlin
  have hy : (fun k => Polynomial.C ((matAct B x ∘ e) k) * Polynomial.X) = forms v L := by
    funext k
    rw [forms, hv, sum_smul_cone]
    simp [matAct, hBe]
  refine ⟨B, e, hB, he, ?_, fun i => ?_⟩
  · rw [eq_bot_iff]
    intro p hp
    rw [Ideal.mem_bot]
    have hp0 : coneMap ℤ (matAct B x ∘ e) p = 0 := RingHom.mem_ker.mp hp
    have h2 := coneMap_map_int (matAct B x ∘ e) p
    rw [hp0, coneMap, hy] at h2
    have h3 : MvPolynomial.map (Int.castRingHom ℚ) p = 0 := hind (by rw [h2, map_zero])
    exact qmap_injective (by rw [qmap, h3, map_zero])
  · set A : MvPolynomial (Fin (D + 1)) ℚ →ₐ[ℚ] Polynomial Ω := aeval (forms v L) with hA
    have hS : coneRing ℚ (matAct B x ∘ e) = A.range := by
      rw [coneRing, coneMap, hy]
    rw [hS]
    have hvi : ∀ t, IsIntegral A.range (v t) := by
      intro t
      obtain ⟨p, hp, hpa⟩ := hint t
      refine ⟨p.map (A.rangeRestrict : MvPolynomial (Fin (D + 1)) ℚ →+* _), hp.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      exact hpa
    rw [show Polynomial.C (matAct B x i) * Polynomial.X = ∑ j, B i j • v j from
      (sum_smul_cone x (B i)).symm]
    refine IsIntegral.sum _ fun j _ => ?_
    rw [Algebra.smul_def]
    refine IsIntegral.mul ?_ (hvi j)
    have hm : algebraMap ℚ (Polynomial Ω) (B i j) ∈ A.range :=
      Subalgebra.algebraMap_mem _ _
    exact isIntegral_algebraMap (R := A.range) (A := Polynomial Ω) (x := ⟨_, hm⟩)
end GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
