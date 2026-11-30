-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_exists_ratio_lb_8764077833b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:30:15.995948+00:00
-- url     : https://prove2.me/submissions/4ef27b3e-3433-4339-877e-8b8ef73c05f7

import Mathlib
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFSExtension
import Theorems.hex_78.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiff_normSqE_a4ac01339e0a
import Theorems.hex_26.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_contDiffAt_ratio_30447269e2cc
import Theorems.hex_30.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_ratio_pos_3c06ba84050c
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_e6.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_normSqE_pos_5cb9d9b38f7b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_b4.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_smul_mem_pts_coord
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 ProjLine
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension
variable {κ : Type} [Fintype κ] {D : ℕ}
variable {Ω : Type} [Field Ω] [CharZero Ω] {x : Ix κ → Ω} {e : Fin (D + 1) → Ix κ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension
theorem _root_.solution (hBP : ProjFrameBasePtFree.Statement) (hfr : IsProjFrame x e) :
    ∃ δ > 0, ∀ z ∈ pts (coordIdeal ℤ x), δ ≤ ratio e z := by
  set S : Set (Ix κ → ℂ) :=
    {z | (∀ f ∈ coordIdeal ℤ x, eval z (map (Int.castRingHom ℂ) f) = 0) ∧ normSqE z = 1} with hSdef
  have hSpts : ∀ z ∈ S, z ∈ pts (coordIdeal ℤ x) := fun z hz =>
    ⟨fun h0 => by
      have h1 := hz.2
      rw [h0, normSqE_zero] at h1
      exact zero_ne_one h1, hz.1⟩
  have hnorm : ∀ z ∈ pts (coordIdeal ℤ x), ∃ z' ∈ S, ratio e z' = ratio e z := by
    intro z hz
    have hq := normSqE_pos hz.1
    have hs := Real.sqrt_pos.mpr hq
    set c : ℂ := (((Real.sqrt (normSqE z))⁻¹ : ℝ) : ℂ) with hcdef
    have hcn : ‖c‖ = (Real.sqrt (normSqE z))⁻¹ := by
      rw [hcdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    have hc : c ≠ 0 := by
      intro h
      rw [h, norm_zero] at hcn
      exact (inv_pos.mpr hs).ne' hcn.symm
    refine ⟨c • z, ⟨(smul_mem_pts_coord x hz hc).2, ?_⟩, ratio_smul e hc z⟩
    rw [normSqE_smul, hcn, inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne']
  have hSc : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have hA : IsClosed
          {z : Ix κ → ℂ | ∀ f ∈ coordIdeal ℤ x, eval z (map (Int.castRingHom ℂ) f) = 0} := by
        have h : {z : Ix κ → ℂ | ∀ f ∈ coordIdeal ℤ x, eval z (map (Int.castRingHom ℂ) f) = 0} =
            ⋂ f ∈ coordIdeal ℤ x, {z | eval z (map (Int.castRingHom ℂ) f) = 0} := by
          ext z
          simp
        rw [h]
        exact isClosed_biInter fun f _ => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
      exact hA.inter (isClosed_eq (contDiff_normSqE (n := 0)).continuous continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : Ix κ → ℂ)) (r := 1)).subset fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      have h1 : ‖z i‖ ^ 2 ≤ 1 := by
        rw [← hz.2, normSqE_eq]
        exact Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [norm_nonneg (z i)]
  have hcont : ContinuousOn (ratio e) S := fun z hz =>
    (contDiffAt_ratio e (hSpts z hz).1 (n := 0)).continuousAt.continuousWithinAt
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    obtain ⟨z', hz', -⟩ := hnorm z hz
    rw [hS] at hz'
    simp at hz'
  · obtain ⟨z0, hz0, hmin⟩ := hSc.exists_isMinOn hS hcont
    refine ⟨ratio e z0, ratio_pos hBP hfr (hSpts z0 hz0), fun z hz => ?_⟩
    obtain ⟨z', hz', hr⟩ := hnorm z hz
    rw [← hr]
    exact hmin hz'
end GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension
