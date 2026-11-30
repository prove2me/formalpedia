-- Prove2me | solution 1 for Gleason.frameFunction_regular_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:14:16.819883+00:00
-- url     : https://prove2.me/submissions/25b9b3c7-e9f9-4ecd-a078-b94e80ce47d5

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
public import Theorems.hex_6a.hex_59.Thm_Gleason_Frame_hq1
public import Theorems.hex_ef.hex_bf.Thm_Gleason_Frame_hrq
public import Theorems.hex_84.hex_d6.Thm_Gleason_Frame_hqq
public import Theorems.hex_33.hex_6d.Thm_Gleason_Frame_orthonormal
public import Theorems.hex_84.hex_f8.Thm_Gleason_Frame_sum_sq
public import Theorems.hex_3a.hex_80.Thm_Gleason_IsFrameFunction_add_rot_of_forall_le
public import Theorems.hex_ce.hex_1f.Thm_Gleason_IsFrameFunction_add_rot_of_forall_ge
public import Theorems.hex_fb.hex_4f.Thm_Gleason_isFrameFunction_quadFrame
public import Theorems.hex_56.hex_67.Thm_Gleason_quadFrame_neg
public import Theorems.hex_87.hex_a1.Thm_Gleason_quadFrame_add_rot_p
public import Theorems.hex_1a.hex_3e.Thm_Gleason_quadFrame_add_rot_r
public import Theorems.hex_2d.hex_a0.Thm_Gleason_quadFrame_nonneg
public import Theorems.hex_d6.hex_0d.Thm_Gleason_quadFrame_le
public import Theorems.hex_1b.hex_38.Thm_Gleason_quadFrame_eq_dotProduct
public import Theorems.hex_d5.hex_98.Thm_Gleason_inner_sq_eq_half_of_vanish
public import Theorems.hex_65.hex_5c.Thm_Gleason_vanish_p_eq_q
public import Theorems.hex_b0.hex_8f.Thm_Gleason_vanish_p_eq_neg_q
public import Theorems.hex_ef.hex_0e.Thm_Gleason_vanish_q_eq_r
public import Theorems.hex_a0.hex_6b.Thm_Gleason_vanish_q_eq_neg_r
public import Theorems.hex_7b.hex_90.Thm_Gleason_IsFrameFunction_add
public import Theorems.hex_a3.hex_9b.Thm_Gleason_IsFrameFunction_eq_of_triple
public import Theorems.hex_56.hex_d7.Thm_Gleason_IsFrameFunction_exists_forall_ge
public import Theorems.hex_8a.hex_f5.Thm_Gleason_IsFrameFunction_exists_forall_le
public import Theorems.hex_fd.hex_2d.Thm_Gleason_IsFrameFunction_exists_orthogonal_lt
public import Theorems.hex_45.hex_97.Thm_Gleason_IsFrameFunction_le_weight_of_nonneg
public import Theorems.hex_4d.hex_c6.Thm_Gleason_IsFrameFunction_neg_apply
public import Theorems.hex_09.hex_cf.Thm_Gleason_IsFrameFunction_sub
public import Theorems.hex_f6.hex_1c.Thm_Gleason_coe_orthonormalBasisOfTriple
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_a1.hex_97.Thm_Gleason_exists_lt_sphereInf_add
public import Theorems.hex_fa.hex_31.Thm_Gleason_isFrameFunction_inner_sq
public import Theorems.hex_ae.hex_5a.Thm_Gleason_latitude_le_one
public import Theorems.hex_8f.hex_bb.Thm_Gleason_norm_rot
public import Theorems.hex_95.hex_c8.Thm_Gleason_sphereInf_le
attribute [local simp] Gleason.coe_orthonormalBasisOfTriple
attribute [local simp] Gleason.colMatrix_apply



set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
namespace Gleason
theorem _root_.solution (f : EuclideanSpace ℝ (Fin 3) → ℝ) {W : ℝ}
    (hf : IsFrameFunction ℝ f W) (h0 : ∀ x, ‖x‖ = 1 → 0 ≤ f x) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.IsSymm ∧ ∀ x, ‖x‖ = 1 → f x = ⇑x ⬝ᵥ (A *ᵥ ⇑x) := by
  have hW : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ W := fun u hu =>
    hf.le_weight_of_nonneg h0 hu
  -- the maximum `M = f p`
  obtain ⟨p, hp, hpM⟩ := hf.exists_forall_le hW h0
  -- the infimum `m`, attained at some `r ⟂ p`: minimise `f + ⟪p, ·⟫²`
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = sphereInf f := ⟨_, rfl⟩
  have hmle : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u := fun u hu => by
    rw [hm]; exact sphereInf_le h0 hu
  have hf2 : IsFrameFunction ℝ (fun s => f s + ⟪p, s⟫_ℝ ^ 2) (W + 1) :=
    hf.add (isFrameFunction_inner_sq hp)
  obtain ⟨r, hr, hrmin⟩ := hf2.exists_forall_ge (M := W + 1) (m := m)
    (fun u hu => by
      show f u + ⟪p, u⟫_ℝ ^ 2 ≤ W + 1
      have := latitude_le_one hp hu
      rw [latitude] at this
      linarith [hW u hu])
    (fun u hu => by
      show m ≤ f u + ⟪p, u⟫_ℝ ^ 2
      linarith [hmle u hu, sq_nonneg ⟪p, u⟫_ℝ])
  have hr2 : f r + ⟪p, r⟫_ℝ ^ 2 ≤ m := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨t, ht, hpt, hft⟩ := hf.exists_orthogonal_lt hpM (m := m)
      (fun ε hε => by
        obtain ⟨u, hu, h⟩ := exists_lt_sphereInf_add (f := f) hε
        exact ⟨u, hu, by rw [hm]; exact h⟩) (ξ := δ) hp (by linarith)
    have h1 : f r + ⟪p, r⟫_ℝ ^ 2 ≤ f t + ⟪p, t⟫_ℝ ^ 2 := hrmin t ht
    rw [hpt, zero_pow two_ne_zero, add_zero] at h1
    linarith
  have hpr : ⟪p, r⟫_ℝ = 0 := by
    have := hmle r hr
    have h2 : ⟪p, r⟫_ℝ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
    exact pow_eq_zero_iff two_ne_zero |>.mp h2
  have hfr : f r = m := by
    have := hmle r hr
    rw [hpr, zero_pow two_ne_zero, add_zero] at hr2
    linarith
  have hrm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f r ≤ f u := fun u hu => by
    rw [hfr]; exact hmle u hu
  -- the frame `(p, q, r)`, the value `α = f q`, and the target form `g`
  obtain ⟨q, hq⟩ : ∃ q : EuclideanSpace ℝ (Fin 3), q = cross r p := ⟨_, rfl⟩
  have F : Frame p q r := ⟨hp, hr, hpr, hq⟩
  have hWsum : f p + f q + f r = W := hf.eq_of_triple F.orthonormal
  obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ, g = quadFrame (f p) (f q) (f r) p q r :=
    ⟨_, rfl⟩
  have hgframe : IsFrameFunction ℝ g (f p + f q + f r) := by
    rw [hg]; exact isFrameFunction_quadFrame F
  -- the pole identities for `f`
  have hfp := hf.add_rot_of_forall_le hp hpM
  have hfr' := hf.add_rot_of_forall_ge hr hrm
  -- `h = g − f` is negated by both rotations and is even
  obtain ⟨h, hh⟩ : ∃ h : EuclideanSpace ℝ (Fin 3) → ℝ, h = fun s => g s - f s := ⟨_, rfl⟩
  have hrotp : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot p s) = -h s := by
    intro s hs
    have h1 := hfp s hs
    have h2 := quadFrame_add_rot_p F (M := f p) (α := f q) (m := f r) s hs
    rw [← hg] at h2
    rw [hh]
    show g (rot p s) - f (rot p s) = -(g s - f s)
    linear_combination h2 - h1 + (1 - latitude p s) * hWsum
  have hrotr : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (rot r s) = -h s := by
    intro s hs
    have h1 := hfr' s hs
    have h2 := quadFrame_add_rot_r F (M := f p) (α := f q) (m := f r) s hs
    rw [← hg] at h2
    rw [hh]
    show g (rot r s) - f (rot r s) = -(g s - f s)
    linear_combination h2 - h1 + (1 - latitude r s) * hWsum
  have heven : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h (-s) = h s := by
    intro s hs
    rw [hh]
    show g (-s) - f (-s) = g s - f s
    rw [hf.neg_apply hs, hg, quadFrame_neg]
  have hhframe : IsFrameFunction ℝ h ((f p + f q + f r) - W) := by
    rw [hh]; exact hgframe.sub hf
  -- `h` vanishes on the sphere; otherwise its maximum `M' > 0` at `p'` contradicts the circle
  -- lemma on the four circles `x = ±y`, `y = ±z`
  have hzero : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → h s = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₀, hs₀, hs₀0⟩ := hcon
    have hbdd_le : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → h u ≤ W := fun u hu => by
      have := quadFrame_le F (M := f p) (α := f q) (m := f r) (hW p hp) (hW q F.hq1)
        (hW r hr) u hu
      rw [← hg] at this
      rw [hh]
      show g u - f u ≤ W
      linarith [h0 u hu]
    have hbdd_ge : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → -W ≤ h u := fun u hu => by
      have := quadFrame_nonneg (p := p) (q := q) (r := r) (h0 p hp) (h0 q F.hq1) (h0 r hr) u
      rw [← hg] at this
      rw [hh]
      show -W ≤ g u - f u
      linarith [hW u hu]
    obtain ⟨p', hp', hp'M⟩ := hhframe.exists_forall_le hbdd_le hbdd_ge
    have hM'pos : 0 < h p' := by
      have h1 := hp'M s₀ hs₀
      have h2 := hp'M _ (norm_rot hp hs₀)
      rw [hrotp s₀ hs₀] at h2
      rcases lt_or_gt_of_ne hs₀0 with h3 | h3 <;> linarith
    -- the pole identity for `h` at `p'`
    have hid : ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 →
        h s + h (rot p' s) = h p' * (3 * ⟪p', s⟫_ℝ ^ 2 - 1) := by
      intro s hs
      have := hhframe.add_rot_of_forall_le hp' hp'M s hs
      rw [this, latitude]
      have hW' : f p + f q + f r - W = 0 := by linarith
      rw [hW']
      ring
    -- the four circles of zeros are at latitude `1/2` from `p'`
    have hc2 : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hc0 : (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
    have hnorm : ∀ a b : EuclideanSpace ℝ (Fin 3), ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫_ℝ = 0 →
        ‖(Real.sqrt 2)⁻¹ • (a - b)‖ = 1 ∧ ‖(Real.sqrt 2)⁻¹ • (a + b)‖ = 1 := by
      intro a b ha hb hab
      have haa : ⟪a, a⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
      have hbb : ⟪b, b⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hb]; norm_num
      have hba : ⟪b, a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hab
      constructor <;> refine norm_eq_one_of_real_inner_self ?_ <;>
        simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
          inner_add_left, inner_add_right, haa, hbb, hab, hba] <;>
        linear_combination 2 * hc2
    obtain ⟨hn1, hn2⟩ := hnorm p q hp F.hq1 F.hpq
    obtain ⟨hn3, hn4⟩ := hnorm q r F.hq1 hr F.hqr
    have hz1 := inner_sq_eq_half_of_vanish hp' hM'pos.ne' hid hn1 fun s hs hns => by
      rw [real_inner_smul_left, inner_sub_left] at hns
      have := (mul_eq_zero.mp hns).resolve_left hc0
      exact vanish_p_eq_q F heven hrotp hrotr s hs (by linarith)
    have hz2 := inner_sq_eq_half_of_vanish hp' hM'pos.ne' hid hn2 fun s hs hns => by
      rw [real_inner_smul_left, inner_add_left] at hns
      have := (mul_eq_zero.mp hns).resolve_left hc0
      exact vanish_p_eq_neg_q F heven hrotp hrotr s hs (by linarith)
    have hz3 := inner_sq_eq_half_of_vanish hp' hM'pos.ne' hid hn3 fun s hs hns => by
      rw [real_inner_smul_left, inner_sub_left] at hns
      have := (mul_eq_zero.mp hns).resolve_left hc0
      exact vanish_q_eq_r F heven hrotp hrotr s hs (by linarith)
    have hz4 := inner_sq_eq_half_of_vanish hp' hM'pos.ne' hid hn4 fun s hs hns => by
      rw [real_inner_smul_left, inner_add_left] at hns
      have := (mul_eq_zero.mp hns).resolve_left hc0
      exact vanish_q_eq_neg_r F heven hrotp hrotr s hs (by linarith)
    rw [real_inner_smul_right, inner_sub_right, mul_pow, hc2] at hz1
    rw [real_inner_smul_right, inner_add_right, mul_pow, hc2] at hz2
    rw [real_inner_smul_right, inner_sub_right, mul_pow, hc2] at hz3
    rw [real_inner_smul_right, inner_add_right, mul_pow, hc2] at hz4
    have hpar := F.sum_sq p'
    rw [hp', one_pow, real_inner_comm p' p, real_inner_comm p' q, real_inner_comm p' r] at hpar
    -- hence `⟪p', q⟫² = 1`, so `p' = ±q`, where `h` vanishes
    have hv : ⟪p', q⟫_ℝ ^ 2 = 1 := by linear_combination hz1 + hz2 + hz3 + hz4 - hpar
    have hp'q : p' = ⟪p', q⟫_ℝ • q := by
      have h2 : ‖p' - ⟪p', q⟫_ℝ • q‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, F.hq1, mul_one,
          Real.norm_eq_abs, sq_abs, hp', one_pow]
        linear_combination (-1 : ℝ) * hv
      exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))
    have hhq : h q = 0 := by
      rw [hh]
      show g q - f q = 0
      rw [hg, quadFrame, F.hpq, F.hqq, F.hrq]; ring
    have hvv : (⟪p', q⟫_ℝ - 1) * (⟪p', q⟫_ℝ + 1) = 0 := by linear_combination hv
    have hp'0 : h p' = 0 := by
      rcases mul_eq_zero.mp hvv with h1 | h1
      · rw [hp'q, sub_eq_zero.mp h1, one_smul]; exact hhq
      · rw [hp'q, show ⟪p', q⟫_ℝ = -1 by linarith, neg_one_smul, heven q F.hq1]; exact hhq
    linarith
  -- conclusion: `f = g` on the sphere, a symmetric quadratic form
  refine ⟨f p • vecMulVec (⇑p) (⇑p) + f q • vecMulVec (⇑q) (⇑q) + f r • vecMulVec (⇑r) (⇑r),
    ?_, fun x hx => ?_⟩
  · refine Matrix.IsSymm.ext fun i j => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    ring
  · have := hzero x hx
    rw [hh] at this
    have h2 : g x - f x = 0 := this
    rw [← quadFrame_eq_dotProduct, ← hg]
    linarith
end Gleason
