-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_isConeTangent_oldPart_088f15571137
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:17:09.338135+00:00
-- url     : https://prove2.me/submissions/2bb73dcc-6b4c-4e05-8b66-516406c0ee47

import Mathlib
import Definitions.hex_72.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphMetric
import Definitions.hex_d2.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphFactor
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_07.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphMetric
import Theorems.hex_31.hex_76.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_pderiv_rename_of_injective_338b5cd9bdc0
import Theorems.hex_ae.hex_68.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_pderiv_rename_of_not_mem_range_4bb86de45a54
import Theorems.hex_95.hex_65.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_oldEmb_injective_d8e5ee262fd7
import Theorems.hex_be.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphMetric_rename_mem_mCoordIdeal_e94e5a73d0b6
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftGraphMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
variable {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.Targets.LiftGraphMetric
theorem _root_.solution {y : (Σ k, ι k) → Ω} {v : Fin r → Ω} {P0 : Ideal (MRing ι)}
    (hP0 : P0 ≤ mCoordIdeal y) {z ξ : (Σ k, addIdx ι r k) → ℂ}
    (hξ : IsConeTangent (Int.castRingHom ℂ) (mCoordIdeal (addBlock y v)) z ξ) :
    IsConeTangent (Int.castRingHom ℂ) P0 (basePart₂ z) (basePart₂ ξ) := by
  intro f hf
  have h := hξ _ (rename_mem_mCoordIdeal y v (hP0 hf))
  rw [map_rename] at h
  have hnone : ∀ i : Fin r, pderiv (⟨none, i⟩ : Σ k, addIdx ι r k)
      (rename (oldEmb r) (map (Int.castRingHom ℂ) f)) = 0 := by
    intro i
    refine pderiv_rename_of_not_mem_range ?_ _
    rintro ⟨p, hp⟩
    exact Option.some_ne_none _ (congrArg Sigma.fst hp)
  have hsum : ∑ q : (Σ k, addIdx ι r k),
      eval z (pderiv q (rename (oldEmb r) (map (Int.castRingHom ℂ) f))) * ξ q =
      ∑ p : (Σ k, ι k), eval (basePart₂ z) (pderiv p (map (Int.castRingHom ℂ) f)) * basePart₂ ξ p := by
    rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_option]
    rw [Finset.sum_eq_zero (fun i _ => by rw [hnone i]; simp), zero_add]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    have e := pderiv_rename_of_injective (oldEmb_injective (r := r)) (⟨k, i⟩ : Σ k, ι k)
      (map (Int.castRingHom ℂ) f)
    simp only [oldEmb] at e
    rw [e, eval_rename]
    rfl
  rw [← hsum]
  exact h
end GroundTheory.Heights₂.Heights.Targets.LiftGraphMetric
