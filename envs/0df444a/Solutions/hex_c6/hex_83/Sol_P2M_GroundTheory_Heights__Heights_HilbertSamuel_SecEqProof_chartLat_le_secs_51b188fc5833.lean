-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_chartLat_le_secs_51b188fc5833
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:46.903539+00:00
-- url     : https://prove2.me/submissions/ce90b839-a666-4ad4-beea-979e9967520c

import Mathlib
import Definitions.hex_70.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecEq
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_6e.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PUpperNormalisation
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Theorems.hex_80.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_swap_mem_2963423d4216
import Theorems.hex_6f.hex_03.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_monVal_swap_d8f77b89d08e
import Theorems.hex_ba.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SecEqProof_monVal_pure_068ddff0393b
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SecEqProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K] [∀ k, DecidableEq (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SecEqProof
theorem _root_.solution (y : (Σ k, ι k) → Ω) {a : K → ℕ} (ha : ∀ k, 1 ≤ a k) {N : ℕ}
    (e : Mono ι a ≃ Fin (N + 1)) (τ : ℕ) {s : Ω} (hs : s ∈ chartLat y (fun k => (a k : ℤ)) τ) :
    s ∈ (Kleiman.twistSys ℤ (svPt y e) (τ : ℤ)).secs := by
  rw [Kleiman.SubSystem.secs, Submodule.mem_iInf]
  intro I
  obtain ⟨j, hj⟩ := I.2.1
  have hzj : monVal y (e.symm j).1 ≠ 0 := (Kleiman.mem_support (svPt y e)).mp (I.2.2 hj)
  have hex : ∀ k, ∃ i, (e.symm j).1 ⟨k, i⟩ ≠ 0 := fun k => by
    have h0 : ∑ i, (e.symm j).1 ⟨k, i⟩ ≠ 0 := by rw [(e.symm j).2 k]; exact Nat.one_le_iff_ne_zero.mp (ha k)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
    exact ⟨i, hi⟩
  choose c hc using hex
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k h0 =>
    hzj (Finset.prod_eq_zero (Finset.mem_univ ⟨k, c k⟩) (by rw [h0, zero_pow (hc k)]))
  have hle : chartRingZ y c ≤ Kleiman.chartRing ℤ (svPt y e) I := by
    rw [chartRingZ, Algebra.adjoin_le_iff]
    rintro _ ⟨⟨k, i⟩, rfl⟩
    refine ⟨X (e ⟨swap (e.symm j).1 ⟨k, c k⟩ ⟨k, i⟩, swap_mem (e.symm j) k (c k) i (hc k)⟩), X j, 1,
      Kleiman.X_mem_monos hj, isHomogeneous_X _ _, isHomogeneous_X _ _, ?_⟩
    simp only [aeval_X, svPt, Equiv.symm_apply_apply]
    rw [div_eq_div_iff (hyc k) hzj, monVal_swap y _ _ _ (hc k), mul_comm]
  have hj0 : svPt y e (e (pure c a)) ^ τ ∈ Kleiman.twistMod ℤ (svPt y e) (τ : ℤ) I :=
    Submodule.subset_span ⟨X (e (pure c a)) ^ τ, 1, 0, τ, one_mem _, isHomogeneous_X_pow _ _,
      isHomogeneous_one _ _, by simp, by simp⟩
  have hmem := Submodule.smul_mem _ (⟨_, hle (hs c hyc)⟩ : Kleiman.chartRing ℤ (svPt y e) I) hj0
  rw [Submodule.restrictScalars_mem]
  change s ∈ Kleiman.twistMod ℤ (svPt y e) (τ : ℤ) I
  convert hmem using 1
  change s = (s * ∏ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * (a k : ℤ)))) * _
  rw [svPt, Equiv.symm_apply_apply, monVal_pure, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one, mul_one]
  intro k _
  rw [← pow_mul, zpow_neg, show (τ : ℤ) * (a k : ℤ) = ((a k * τ : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero _ (hyc k))]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SecEqProof
