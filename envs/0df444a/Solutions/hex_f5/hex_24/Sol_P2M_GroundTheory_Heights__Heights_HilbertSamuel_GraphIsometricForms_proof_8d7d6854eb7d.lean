-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometricForms_proof_8d7d6854eb7d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:15:29.707586+00:00
-- url     : https://prove2.me/submissions/ff0f2696-d045-45a9-9d13-3086f23361d4

import Mathlib
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
import Definitions.hex_d6.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGraphIsometric
import Definitions.hex_2c.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGraphChangeOfModel
import Definitions.hex_0d.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGraphIsometricForms
import Definitions.hex_f5.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGraphIsometricForms
import Theorems.hex_3c.hex_08.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometricForms_extend_inl_inl_c418d38dfeb6
import Theorems.hex_4a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometricForms_extend_inl_inr_9e11f0f761a9
import Theorems.hex_51.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometricForms_extend_inr_inr_28b0ddbfc99d
import Theorems.hex_56.hex_55.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometricForms_extend_inr_inl_33cc3b99f307
import Theorems.hex_e3.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometricForms_rename_mem_graphIdeal_dea023b31391
import Theorems.hex_18.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometricForms_minor_mem_9d3fc2e3a119
import Theorems.hex_5a.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometricForms_isMultiHomog_num_87af11e3e52a
import Theorems.hex_d4.hex_55.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometricForms_isMultiHomog_den_99f15a94139a
import Theorems.hex_4f.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometricForms_num_den_not_mem_fc51e55aaf89
import Theorems.hex_01.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometricForms_exists_unit_e6847bea0649
import Theorems.hex_70.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphChangeOfModel_exists_form_not_mem_96d674878670
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_divCycle_eq_of_local_4c1557f3b5d9
import Theorems.hex_b6.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_exists_unit_e7832c878c51
import Theorems.hex_7e.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_isMultiHomog_den_b8412c92fdca
import Theorems.hex_66.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_isMultiHomog_num_381f962a8479
import Theorems.hex_a3.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_minor_mem_663e0dfb408f
import Theorems.hex_93.hex_59.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_norm_factor_6adade5e21d3
import Theorems.hex_ff.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_num_den_not_mem_c51964657b3c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.GraphIsometricForms
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GraphIsometricForms
theorem _root_.solution : GraphIsometricForms.Statement := by
  intro K _ ι _ K₂ _ ι₂ _ P d g δ B₁ B B₁' B' hP hgh hBP ha hh hpl hpr
  classical
  have hPp : P.IsPrime := hP.2.1.1
  choose j hj using GraphChangeOfModel.exists_form_not_mem hP hBP
  obtain ⟨hf, hg⟩ := num_den_not_mem hPp g hj B.a
  refine ⟨num g j B.a, den g j B.a, _, _, isMultiHomog_num hgh j B.a, isMultiHomog_den hgh j B.a, hf, hg, ?_,
    GraphIsometric.divCycle_eq_of_local fun W hW hΓW hrel => exists_unit hBP j B.a hW hΓW hrel, ?_⟩
  · intro x
    rw [hpl.1, hpr.1]
    rcases x with k | k
    · rw [pullDeg, pullDeg, extend_inl_inl, extend_inr_inl, ha k]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, extend_inl_inl, Pi.single_apply,
        reduceCtorEq, if_false, mul_zero, add_zero, zero_add]
      push_cast
      rw [← Finset.sum_sub_distrib, sub_zero]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [← sub_mul, Int.toNat_sub_toNat_neg]
    · rw [pullDeg, pullDeg, extend_inl_inr, extend_inr_inr]
      simp [Finset.sum_apply, Pi.single_apply]
      omega
  · intro z hz
    set x : (Σ k, ι k) → ℂ := fun p => z (inlV p) with hxdef
    set y : (Σ k, ι₂ k) → ℂ := fun q => z (inrV q) with hydef
    have hev : ∀ p : MRing ι,
        eval z (map (Int.castRingHom ℂ) (rename (inlV (ι₂ := ι₂)) p)) = eval x (map (Int.castRingHom ℂ) p) := by
      intro p
      rw [map_rename, eval_rename]
      rfl
    have hx : x ∈ mcPts P := by
      refine ⟨fun k => hz.1 (Sum.inl k), fun p hp => ?_⟩
      rw [← hev]
      exact hz.2 _ (rename_mem_graphIdeal g hp)
    have hlin : ∀ q, eval z (map (Int.castRingHom ℂ) (rename inlV (g q))) = formApply g x q := by
      intro q
      rw [hev]
      rfl
    have hyev : ∀ q, eval z (map (Int.castRingHom ℂ) (X (inrV q) : MRing (Sum.elim ι ι₂))) = y q := by
      intro q
      simp [hydef]
    have hminor : ∀ k (j₁ j₂ : ι₂ k),
        y ⟨k, j₁⟩ * formApply g x ⟨k, j₂⟩ = y ⟨k, j₂⟩ * formApply g x ⟨k, j₁⟩ := by
      intro k j₁ j₂
      have h := hz.2 _ (minor_mem P g k j₁ j₂)
      simp only [map_sub, map_mul, hlin, hyev] at h
      exact sub_eq_zero.mp h
    have hgx : ∀ k, ∃ j', formApply g x ⟨k, j'⟩ ≠ 0 := by
      intro k
      by_contra hall
      push Not at hall
      choose i hi using hx.1
      obtain ⟨N, hN⟩ := hBP k i
      let φ : MRing ι →+* ℂ := (eval x).comp (map (Int.castRingHom ℂ))
      have hle : P ⊔ Ideal.span (Set.range fun j' : ι₂ k => g ⟨k, j'⟩) ≤ RingHom.ker φ := by
        refine sup_le (fun p hp => RingHom.mem_ker.mpr (hx.2 p hp))
          (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j' => ?_))
        exact RingHom.mem_ker.mpr (hall j')
      have h0 := RingHom.mem_ker.mp (hle hN)
      have hne : φ ((∏ k', (X ⟨k', i k'⟩ : MRing ι)) ^ N) ≠ 0 := by
        simp only [φ, map_pow, map_prod, RingHom.comp_apply, map_X, eval_X]
        exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k' _ => hi k')
      exact hne h0
    choose jx hjx using hgx
    set c : K₂ → ℂ := fun k => y ⟨k, jx k⟩ / formApply g x ⟨k, jx k⟩ with hcdef
    have hyc : ∀ q : Σ k, ι₂ k, y q = c q.1 * formApply g x q := by
      rintro ⟨k, j₁⟩
      simp only [hcdef]
      rw [div_mul_eq_mul_div, eq_div_iff (hjx k)]
      exact hminor k j₁ (jx k)
    have hc : ∀ k, c k ≠ 0 := by
      intro k hck
      obtain ⟨j₁, hj₁⟩ := hz.1 (Sum.inr k)
      have h := hyc ⟨k, j₁⟩
      rw [hck, zero_mul] at h
      exact hj₁ h
    have hB' : B'.h z = (∏ k, ‖c k‖ ^ B.a k) * B.h (formApply g x) := by
      rw [hpr.2 z, ← B.smul c _ hc]
      congr 1
      funext q
      exact hyc q
    have hB₁' : B₁'.h z = B.h (formApply g x) := by
      rw [hpl.2 z]
      exact hh x hx
    rw [hB', hB₁', num, den]
    simp only [map_prod, map_mul, map_pow, hlin, hyev, hyc, norm_prod, norm_mul, norm_pow]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    exact GraphIsometric.norm_factor (norm_ne_zero_iff.mpr (hc k)) _ _
end GroundTheory.Heights₂.Heights.HilbertSamuel.GraphIsometricForms
