-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagForms_proof_76ee866dcf5f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T16:15:19.174273+00:00
-- url     : https://prove2.me/submissions/a5781f50-eaa6-4a26-a272-f815151949dd

import Mathlib
import Definitions.hex_ac.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagDiv
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_fc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagForms
import Theorems.hex_4e.hex_99.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_exists_detE_ne_ee895c1b2f58
import Theorems.hex_a1.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_exists_dual_pair_2eb99c930643
import Theorems.hex_2d.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_lineVal_cross_520c123127dc
import Theorems.hex_93.hex_45.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_dForm_sum_eq_zero_7bd74a0be70b
import Theorems.hex_04.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_mul_dForm_mem_d4036de9473e
import Theorems.hex_a9.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_mul_010d2e230716
import Theorems.hex_fe.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_sub_07568bbd02a8
import Theorems.hex_e5.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_X_3253346bc4cf
import Theorems.hex_b9.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_pow_dbc197f278ca
import Theorems.hex_66.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_of_eq_4cde1a2b5f0a
import Theorems.hex_14.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_exists_form_ab789fb00c5d
import Theorems.hex_4a.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_not_mem_ker_iff_aeval_ne_69965e549228


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open DiagonalForms
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagForms
theorem _root_.solution : DiagForms.Statement := by
  intro Ω _ ι ν κ _ _ _ E _ _ Φ _ _ x B e φ δ hsec hgen hdet hx a _
  classical
  obtain ⟨i, hi⟩ := hx
  obtain ⟨u, hu, w, hw, huw⟩ := exists_detE_ne B i hi e
  obtain ⟨l, hl⟩ : ∃ l, δ l ≠ 0 := by
    by_contra h
    push Not at h
    have hspan : Submodule.span (chartRing ℤ x i) (Set.range fun l => (x i)⁻¹ * δ l) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨l, rfl⟩
      simp [h l]
    have := (hdet i hi).2 u hu w hw
    rw [hspan, Submodule.mem_bot] at this
    exact huw this
  obtain ⟨ψ₀, h₀, ψ₁, h₁, hψ⟩ := exists_dual_pair B i hi e
  obtain ⟨k, k', hk⟩ : ∃ k k', φ k (e 0) * φ k' (e 1) - φ k' (e 0) * φ k (e 1) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨c₀, -, rfl⟩ := hgen i hi ψ₀ h₀
    obtain ⟨c₁, -, rfl⟩ := hgen i hi ψ₁ h₁
    exact hψ (dForm_sum_eq_zero e φ h c₀ c₁ (x i)⁻¹)
  obtain ⟨r, hr, hrD⟩ := mul_dForm_mem B e φ hsec i hi k k' ((hdet i hi).1 l)
  obtain ⟨N, F, hF, hFv⟩ := exists_form (ν := ν) (κ := κ) (Φ := Φ) x δ e φ (a 0) (a 1) i hi hr
  have hg : IsMultiHomog ((X ⟨T.WBlk.base, i⟩ : MRing (T.wwIdx ι ν κ)) ^ N * X ⟨T.WBlk.det, l⟩ *
      (X ⟨T.WBlk.line0, k⟩ * X ⟨T.WBlk.line1, k'⟩ - X ⟨T.WBlk.line0, k'⟩ * X ⟨T.WBlk.line1, k⟩)) (T.wwDeg N 1) := by
    have := isMultiHomog_mul
      (isMultiHomog_mul (isMultiHomog_pow (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.base i) N)
        (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.det l))
      (isMultiHomog_sub
        (isMultiHomog_mul (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.line0 k)
          (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.line1 k'))
        (isMultiHomog_mul (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.line0 k')
          (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.line1 k)))
    refine isMultiHomog_of_eq this ?_
    funext b
    cases b <;> simp [T.wwDeg]
  have hh : IsMultiHomog ((X ⟨T.WBlk.base, i⟩ : MRing (T.wwIdx ι ν κ)) ^ 3 * F) (T.wwDeg (N + 3) 0) := by
    have := isMultiHomog_mul (isMultiHomog_pow (isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.base i) 3) hF
    refine isMultiHomog_of_eq this ?_
    funext b
    cases b <;> simp [T.wwDeg]
    omega
  have hkey : x i ^ 3 * (x i ^ N * r) =
      x i ^ N * δ l * (φ k (e 0) * φ k' (e 1) - φ k' (e 0) * φ k (e 1)) := by
    rw [mul_assoc (x i ^ N), hrD]
    ring
  have hhv : aeval (T.wwCoord x δ e φ (a 0) (a 1)) ((X ⟨T.WBlk.base, i⟩ : MRing (T.wwIdx ι ν κ)) ^ 3 * F) =
      algebraMap Ω Φ (x i ^ N * δ l * (φ k (e 0) * φ k' (e 1) - φ k' (e 0) * φ k (e 1))) := by
    rw [map_mul, map_pow, aeval_X, hFv, ← hkey]
    show algebraMap Ω Φ (x i) ^ 3 * _ = _
    simp only [map_mul, map_pow]
  refine ⟨N, _, _, hg, hh, ?_, ?_⟩
  · show _ ∉ RingHom.ker (T.multiConeMap (T.wwCoord x δ e φ (a 0) (a 1)))
    rw [DiagRAux.not_mem_ker_iff_aeval_ne _ _ _ hh, hhv]
    exact (map_ne_zero _).2 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hi) hl) hk)
  · rw [hhv]
    simp only [map_mul, map_sub, map_pow, aeval_X]
    show algebraMap Ω Φ (x i) ^ N * algebraMap Ω Φ (δ l) *
        (T.lineVal e (φ k) (a 0) * T.lineVal e (φ k') (a 1) - T.lineVal e (φ k') (a 0) * T.lineVal e (φ k) (a 1)) =
      T.diagSec a * (algebraMap Ω Φ (x i) ^ N * algebraMap Ω Φ (δ l) *
        (algebraMap Ω Φ (φ k (e 0)) * algebraMap Ω Φ (φ k' (e 1)) -
          algebraMap Ω Φ (φ k' (e 0)) * algebraMap Ω Φ (φ k (e 1))))
    rw [lineVal_cross, T.diagSec]
    simp only [map_mul, map_sub]
    ring
end DiagForms
end GroundTheory.Heights₂.Heights.Inter
