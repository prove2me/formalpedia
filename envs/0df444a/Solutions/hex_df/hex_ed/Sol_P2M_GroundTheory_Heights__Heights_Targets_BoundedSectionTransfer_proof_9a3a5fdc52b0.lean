-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_proof_9a3a5fdc52b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:52:06.667261+00:00
-- url     : https://prove2.me/submissions/8158529a-1495-4152-bab2-841f7d894057

import Mathlib
import Definitions.hex_0b.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StBoundedSectionTransfer
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_91.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogXpow
import Definitions.hex_d9.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PBoundedSectionTransfer
import Theorems.hex_f7.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_mem_mCoordIdeal_iff_0a43e6aa7785
import Theorems.hex_6c.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_aeval_eq_zero_iff_1aee2b1619c1
import Theorems.hex_18.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_rel_iff_4d9dbfccafa3
import Theorems.hex_da.hex_79.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_aeval_xpow_0314ba28fc63
import Theorems.hex_7c.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_exists_form_620058d15891
import Theorems.hex_a6.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_mem_chartRingZ_0eec368223fc
import Theorems.hex_34.hex_15.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_chart_iff_e45c5732aaf1
import Theorems.hex_c9.hex_10.Thm_P2M_GroundTheory_Heights__Heights_Targets_BoundedSectionTransfer_coord_ne_zero_iff_a424f8777936
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_61.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_isMultiHomog_mul_54a3e4a2e43a
import Theorems.hex_97.hex_e2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_X__ddfde4c79f12
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul
import Theorems.hex_81.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_xpow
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
namespace GroundTheory.Heights₂.Heights.Targets
namespace BoundedSectionTransfer
theorem _root_.solution : BoundedSectionTransfer.Statement := by
  intro K _ ι _ Ω Ω' _ _ y y' d A τ c s' hvar hP hs' hs0 hb
  classical
  open BoundedSectionTransfer in
  have hchart : ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → ∀ k, y' ⟨k, c k⟩ ≠ 0 :=
    fun c hc k ↦ (coord_ne_zero_iff hP k (c k)).1 (hc k)
  have huv : ∀ k, ((((τ : ℤ) * A.a k).toNat : ℕ) : ℤ) = (((-((τ : ℤ) * A.a k)).toNat : ℕ) : ℤ) + τ * A.a k :=
    fun k ↦ by linarith [Int.toNat_sub_toNat_neg ((τ : ℤ) * A.a k)]
  obtain ⟨c0, hc0⟩ : ∃ c0 : ∀ k, ι k, ∀ k, y ⟨k, c0 k⟩ ≠ 0 := by
    have hrel := hvar.2.1.2.2
    refine ⟨fun k ↦ (hrel k).choose, fun k h ↦ (hrel k).choose_spec ?_⟩
    rw [BoundedSectionTransfer.mem_mCoordIdeal_iff y (ArakelovGeometry.isMultiHomog_X' k _), aeval_X]
    exact h
  obtain ⟨δ, G, hG, hGv⟩ :=
    BoundedSectionTransfer.exists_form y' c0 (hchart c0 hc0) (hs' c0 (hchart c0 hc0))
  have hN' := (BoundedSectionTransfer.chart_iff y' c0 (hchart c0 hc0) (fun k ↦ (τ : ℤ) * A.a k) s' G δ).1 hGv
  have hNh := ArakelovGeometry.isMultiHomog_mul hG (ArakelovGeometry.isMultiHomog_xpow c0 fun k ↦ ((τ : ℤ) * A.a k).toNat)
  have hDh := ArakelovGeometry.isMultiHomog_xpow c0 (δ + fun k ↦ (-((τ : ℤ) * A.a k)).toNat)
  have hD0 : ∀ {Ω : Type} [Field Ω] (x : (Σ k, ι k) → Ω), (∀ k, x ⟨k, c0 k⟩ ≠ 0) →
      aeval x (ArakelovGeometry.xpow c0 (δ + fun k ↦ (-((τ : ℤ) * A.a k)).toNat)) ≠ 0 := fun x hx ↦ by
    rw [BoundedSectionTransfer.aeval_xpow]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hx k)
  set s : Ω := aeval y (G * ArakelovGeometry.xpow c0 fun k ↦ ((τ : ℤ) * A.a k).toNat) /
    aeval y (ArakelovGeometry.xpow c0 (δ + fun k ↦ (-((τ : ℤ) * A.a k)).toNat)) with hs_def
  have hNs : aeval y (G * ArakelovGeometry.xpow c0 fun k ↦ ((τ : ℤ) * A.a k).toNat) =
      s * aeval y (ArakelovGeometry.xpow c0 (δ + fun k ↦ (-((τ : ℤ) * A.a k)).toNat)) := by
    rw [hs_def, div_mul_cancel₀ _ (hD0 y hc0)]
  have key : ∀ (dg dh : K → ℕ) (g h : MRing ι), IsMultiHomog g dg → IsMultiHomog h dh →
      (∀ k, (dg k : ℤ) = dh k + τ * A.a k) → (aeval y g = s * aeval y h ↔ aeval y' g = s' * aeval y' h) := by
    intro dg dh g h hg hh hdeg
    refine BoundedSectionTransfer.rel_iff hP hNh hDh hg hh ?_ (hD0 y hc0) (hD0 y' (hchart c0 hc0)) hNs hN'
    funext k
    have h1 := hdeg k
    have h2 := huv k
    simp only [Pi.add_apply]
    generalize ((τ : ℤ) * A.a k).toNat = a at h2 ⊢
    generalize (-((τ : ℤ) * A.a k)).toNat = b at h2 ⊢
    generalize (τ : ℤ) * A.a k = w at h1 h2
    omega
  refine ⟨s, fun c hc ↦ ?_, fun h0 ↦ ?_, ?_⟩
  · obtain ⟨δc, Gc, hGc, hGcv⟩ :=
      BoundedSectionTransfer.exists_form y' c (hchart c hc) (hs' c (hchart c hc))
    have h1 := (BoundedSectionTransfer.chart_iff y' c (hchart c hc) (fun k ↦ (τ : ℤ) * A.a k) s' Gc δc).1 hGcv
    have h2 := (key _ _ _ _ (ArakelovGeometry.isMultiHomog_mul hGc
      (ArakelovGeometry.isMultiHomog_xpow c fun k ↦ ((τ : ℤ) * A.a k).toNat))
      (ArakelovGeometry.isMultiHomog_xpow c (δc + fun k ↦ (-((τ : ℤ) * A.a k)).toNat)) (fun k ↦ by simp only [Pi.add_apply, Nat.cast_add]; linarith [huv k])).2 h1
    have h3 := (BoundedSectionTransfer.chart_iff y c hc (fun k ↦ (τ : ℤ) * A.a k) s Gc δc).2 h2
    have h4 := BoundedSectionTransfer.mem_chartRingZ y c hGc
    have hone : ∏ k, (y ⟨k, c k⟩ ^ δc k * y ⟨k, c k⟩ ^ (-(δc k : ℤ))) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ (hc k))]
    convert h4 using 1
    rw [h3, mul_assoc (s * _), ← Finset.prod_mul_distrib, hone, mul_one]
  · have h1 : aeval y (G * ArakelovGeometry.xpow c0 fun k ↦ ((τ : ℤ) * A.a k).toNat) = 0 := by rw [hNs, h0, zero_mul]
    rw [BoundedSectionTransfer.aeval_eq_zero_iff hP hNh, hN'] at h1
    exact mul_ne_zero hs0 (hD0 y' (hchart c0 hc0)) h1
  · intro dg dh g h z hg hh hdeg hrel hz
    rw [hP] at hb
    exact hb dg dh g h z hg hh hdeg ((key dg dh g h hg hh hdeg).1 hrel) hz
end BoundedSectionTransfer
end GroundTheory.Heights₂.Heights.Targets
