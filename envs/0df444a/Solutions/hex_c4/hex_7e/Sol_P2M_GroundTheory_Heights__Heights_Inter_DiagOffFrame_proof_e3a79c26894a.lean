-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_DiagOffFrame_proof_e3a79c26894a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:36:11.70416+00:00
-- url     : https://prove2.me/submissions/0c5516f3-7e4f-47cd-8bff-51cc6c68a466

import Mathlib
import Definitions.hex_0b.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsDiagOffPair
import Definitions.hex_fc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagForms
import Definitions.hex_15.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagOffFrame
import Theorems.hex_bd.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOffFrame_exists_minor_not_mem_0177843e1511
import Theorems.hex_0a.hex_44.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOffFrame_aeval_X_base_cbfa34ec11bc
import Theorems.hex_64.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOffFrame_aeval_X_det_505467d04c1b
import Theorems.hex_16.hex_44.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOffFrame_isMultiHomog_Xbase_pow_b31bf8e0bc36
import Theorems.hex_b0.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOffFrame_wwDeg_add_3ef7064afb1d
import Theorems.hex_a5.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOffFrame_mem_wwIdeal_of_aeval_eq_zero_25b295e2b105
import Theorems.hex_a7.hex_05.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalOffFrame_exists_contr_19191a06dc04
import Theorems.hex_f7.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_dForm_mul_detE_a9f52006746c
import Theorems.hex_14.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_exists_form_ab789fb00c5d
import Theorems.hex_e5.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_X_3253346bc4cf
import Theorems.hex_a9.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_mul_010d2e230716
import Theorems.hex_66.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_of_eq_4cde1a2b5f0a
import Theorems.hex_fe.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_isMultiHomog_sub_07568bbd02a8
import Theorems.hex_04.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagonalForms_mul_dForm_mem_d4036de9473e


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
open DiagonalOffFrame
namespace GroundTheory.Heights₂.Heights.Inter
namespace DiagOffFrame
theorem _root_.solution : DiagOffFrame.Statement := by
  intro Ω _ ι ν κ _ _ _ E _ _ Φ _ _ x B e φ δ hsec hgen hdet _ a _ W hW hrel hle
  classical
  have hbase : ∃ i : ι, (X ⟨T.WBlk.base, i⟩ : MRing (T.wwIdx ι ν κ)) ∉ W := hrel T.WBlk.base
  obtain ⟨i, hXi'⟩ := hbase
  have hi : x i ≠ 0 := by
    intro h0
    refine hXi' (hle (mem_wwIdeal_of_aeval_eq_zero x δ e φ (a 0) (a 1)
      (DiagonalForms.isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.base i) ?_))
    rw [aeval_X_base, h0, map_zero]
  obtain ⟨q, hq, hqW⟩ := exists_contr x δ e φ (a 0) (a 1) i hi W hW hle hXi'
  obtain ⟨u, hu, w, hw, ψ, hψ, ψ', hψ', m, hm, hmv⟩ := exists_minor_not_mem B i hi q hq
  have hr : ∀ (l : ν) (k k' : κ), ∃ r : chartRing ℤ x i, δ l * dualMinor e φ k k' = x i ^ 3 * r :=
    fun l k k' =>
      let ⟨r, hr, h⟩ := DiagonalForms.mul_dForm_mem B e φ hsec i hi k k' ((hdet i hi).1 l)
      ⟨⟨r, hr⟩, h⟩
  choose r hrv using hr
  obtain ⟨l, k, k', hlkk⟩ : ∃ l k k', r l k k' ∉ q := by
    by_contra hall
    push Not at hall
    obtain ⟨c, hc, rfl⟩ := hgen i hi ψ hψ
    obtain ⟨c', hc', rfl⟩ := hgen i hi ψ' hψ'
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun (chartRing ℤ x i)).1 ((hdet i hi).2 u hu w hw)
    have hD : (∑ k, c k • (x i)⁻¹ • φ k) (e 0) * (∑ k, c' k • (x i)⁻¹ • φ k) (e 1) -
        (∑ k, c' k • (x i)⁻¹ • φ k) (e 0) * (∑ k, c k • (x i)⁻¹ • φ k) (e 1) =
        ∑ k, ∑ k', c k * c' k' * ((x i)⁻¹ ^ 2 * dualMinor e φ k k') := by
      rw [mul_comm ((∑ k, c' k • (x i)⁻¹ • φ k) (e 0))]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k' _ => ?_
      simp only [dualMinor]
      ring
    have hdet' : T.detE e u w = ∑ l, (d l : Ω) * ((x i)⁻¹ * δ l) := by
      rw [← hd]
      simp only [Subalgebra.smul_def, smul_eq_mul]
    have hsum : (m : Ω) = ((∑ k, ∑ k', ∑ l, (⟨c k, hc k⟩ : chartRing ℤ x i) * ⟨c' k', hc' k'⟩ * d l *
        r l k k' : chartRing ℤ x i) : Ω) := by
      rw [hmv, ← DiagonalForms.dForm_mul_detE e, hD, hdet']
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hrl : (r l k k' : Ω) = (x i ^ 3)⁻¹ * (δ l * dualMinor e φ k k') := by
        rw [hrv]
        field_simp
      rw [hrl]
      field_simp
    apply hm
    rw [Subtype.ext hsum]
    exact Ideal.sum_mem _ fun k _ => Ideal.sum_mem _ fun k' _ => Ideal.sum_mem _ fun l _ =>
      Ideal.mul_mem_left _ _ (hall l k k')
  have hG3 : ∀ {N : ℕ} {F : MRing (T.wwIdx ι ν κ)}, IsMultiHomog F (T.wwDeg N 0) →
      IsMultiHomog ((X ⟨T.WBlk.base, i⟩ : MRing (T.wwIdx ι ν κ)) ^ 3 * F) (T.wwDeg (N + 3) 0) := by
    intro N F hF
    rw [Nat.add_comm, ← wwDeg_add]
    exact DiagonalForms.isMultiHomog_mul (isMultiHomog_Xbase_pow i 3) hF
  obtain ⟨N, F, hF, hFv⟩ := DiagonalForms.exists_form (ν := ν) (κ := κ) (Φ := Φ) x δ e φ (a 0) (a 1) i hi
    (r l k k').2
  have hFW : F ∉ W := hqW _ hlkk N F hF hFv
  have hGW : (X ⟨T.WBlk.base, i⟩ : MRing (T.wwIdx ι ν κ)) ^ 3 * F ∉ W := fun h =>
    (hW.mem_or_mem h).elim (fun h3 => hXi' (hW.mem_of_pow_mem _ h3)) hFW
  have hGv : aeval (T.wwCoord x δ e φ (a 0) (a 1)) ((X ⟨T.WBlk.base, i⟩ : MRing (T.wwIdx ι ν κ)) ^ 3 * F) =
      algebraMap Ω Φ (x i ^ N * δ l * dualMinor e φ k k') := by
    have key : x i ^ 3 * (x i ^ N * (r l k k' : Ω)) = x i ^ N * δ l * dualMinor e φ k k' := by
      rw [mul_assoc (x i ^ N), hrv]
      ring
    rw [map_mul, map_pow, aeval_X_base, hFv, ← key]
    simp only [map_mul, map_pow]
  have hXl : (X ⟨T.WBlk.det, l⟩ : MRing (T.wwIdx ι ν κ)) ∉ W := by
    intro hl
    have hdet0 : ∃ l' : ν, (X ⟨T.WBlk.det, l'⟩ : MRing (T.wwIdx ι ν κ)) ∉ W := hrel T.WBlk.det
    obtain ⟨l', hl''⟩ := hdet0
    obtain ⟨M, F', hF', hFv'⟩ := DiagonalForms.exists_form (ν := ν) (κ := κ) (Φ := Φ) x δ e φ (a 0) (a 1) i hi
      (r l' k k').2
    have hdiff : (X ⟨T.WBlk.det, l'⟩ : MRing (T.wwIdx ι ν κ)) * X ⟨T.WBlk.base, i⟩ ^ M *
        (X ⟨T.WBlk.base, i⟩ ^ 3 * F) -
        X ⟨T.WBlk.det, l⟩ * X ⟨T.WBlk.base, i⟩ ^ N * (X ⟨T.WBlk.base, i⟩ ^ 3 * F') ∈ W := by
      refine hle (mem_wwIdeal_of_aeval_eq_zero x δ e φ (a 0) (a 1)
        (β := Pi.single T.WBlk.det 1 + T.wwDeg M 0 + T.wwDeg (N + 3) 0) ?_ ?_)
      · refine DiagonalForms.isMultiHomog_sub (DiagonalForms.isMultiHomog_mul (DiagonalForms.isMultiHomog_mul
          (DiagonalForms.isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.det l') (isMultiHomog_Xbase_pow i M))
          (hG3 hF)) ?_
        refine DiagonalForms.isMultiHomog_of_eq (DiagonalForms.isMultiHomog_mul (DiagonalForms.isMultiHomog_mul
          (DiagonalForms.isMultiHomog_X (ι := T.wwIdx ι ν κ) T.WBlk.det l) (isMultiHomog_Xbase_pow i N))
          (hG3 hF')) ?_
        funext b
        cases b <;> simp [T.wwDeg, Pi.single_apply] <;> omega
      · have h1 := congrArg (algebraMap Ω Φ) (hrv l k k')
        have h2 := congrArg (algebraMap Ω Φ) (hrv l' k k')
        simp only [map_mul, map_pow] at h1 h2
        simp only [map_sub, map_mul, map_pow, aeval_X_det, aeval_X_base, hFv, hFv']
        linear_combination
          (-(algebraMap Ω Φ (δ l') * algebraMap Ω Φ (x i) ^ M * algebraMap Ω Φ (x i) ^ N)) * h1 +
            (algebraMap Ω Φ (δ l) * algebraMap Ω Φ (x i) ^ N * algebraMap Ω Φ (x i) ^ M) * h2
    have h3 := W.add_mem hdiff (W.mul_mem_right (X ⟨T.WBlk.base, i⟩ ^ 3 * F')
      (W.mul_mem_right (X ⟨T.WBlk.base, i⟩ ^ N) hl))
    rw [sub_add_cancel] at h3
    rcases hW.mem_or_mem h3 with h | h
    · rcases hW.mem_or_mem h with h | h
      · exact hl'' h
      · exact hXi' (hW.mem_of_pow_mem _ h)
    · exact hGW h
  exact ⟨i, l, k, k', hXi', hXl, N, _, hG3 hF, hGv, hGW⟩
end DiagOffFrame
end GroundTheory.Heights₂.Heights.Inter
