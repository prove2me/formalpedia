-- Prove2me | solution 1 for Annulus.rect_mem_hull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:21.556386+00:00
-- url     : https://prove2.me/submissions/ae6af74d-85d8-455b-80b3-0111cdc126d9

module
public import Definitions.hex_d6.hex_ee.Def_PlanksLean_Overlap_Geometry
public import Definitions.hex_b5.hex_89.Def_PlanksLean_Overlap_Hull
public import Theorems.hex_c5.hex_cc.Thm_Annulus_mem_chord
public import Theorems.hex_b7.hex_41.Thm_Annulus_chord_subset_hull_left
public import Theorems.hex_cb.hex_7e.Thm_Annulus_chord_subset_hull_right
public import Theorems.hex_00.hex_9e.Thm_Annulus_Plank_eq_of_mem_centerLine
public import Theorems.hex_fe.hex_f8.Thm_Annulus_Plank_mem_centerLine
public import Theorems.hex_09.hex_c7.Thm_Annulus_inner_J_comm_abs
public import Theorems.hex_22.hex_ce.Thm_Annulus_kRho_pos
public import Theorems.hex_fd.hex_fb.Thm_Annulus_norm_sq_frame


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
set_option maxHeartbeats 1000000
namespace Annulus
theorem _root_.solution {P Q : Plank} (hP : |P.mid| ≤ 7 / 100 * kRho) (hQ : |Q.mid| ≤ 3 / 4 * kRho)
    {c : Plane} (hcP : c ∈ P.centerLine) (hcQ : c ∈ Q.centerLine)
    (hs : 0 < |inner ℝ (J P.n) Q.n|) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ u v : ℝ, |u| ≤ 3 / 5 * kRho → 0 ≤ v →
      v ≤ 11 / 100 * kRho * |inner ℝ (J P.n) Q.n| →
      P.mid • P.n + u • J P.n + (σ * v) • P.n ∈ hull P Q := by
  have hρ := kRho_pos
  set s := |inner ℝ (J P.n) Q.n| with hs_def
  set n := P.n
  set e := J P.n
  have hnn : inner ℝ n n = 1 := by rw [real_inner_self_eq_norm_sq, P.norm_n]; norm_num
  have hen : inner ℝ e n = 0 := inner_J_self _
  have hee : inner ℝ e e = 1 := by rw [inner_J_J]; exact hnn
  have hne : inner ℝ n e = 0 := inner_self_J _
  -- far endpoint of the second chord
  set tc := inner ℝ c (J Q.n)
  set b0 := √(kRho ^ 2 - Q.mid ^ 2)
  have hQsq : Q.mid ^ 2 ≤ (3 / 4 * kRho) ^ 2 := by rw [← sq_abs]; gcongr
  have hb0sq : b0 ^ 2 = kRho ^ 2 - Q.mid ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb0 : 66 / 100 * kRho ≤ b0 := by
    rw [show 66 / 100 * kRho = √((66 / 100 * kRho) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    nlinarith
  set ε : ℝ := if 0 ≤ tc then -1 else 1
  set E : Plane := Q.mid • Q.n + (ε * b0) • J Q.n
  have hQnn : inner ℝ Q.n Q.n = 1 := by rw [real_inner_self_eq_norm_sq, Q.norm_n]; norm_num
  have hEchord : E ∈ chord Q := by
    rw [mem_chord]
    constructor
    · simp only [E, inner_add_left, inner_smul_left, hQnn, inner_J_self, RCLike.conj_to_real]
      ring
    · have : ‖E‖ ^ 2 = kRho ^ 2 := by
        rw [norm_sq_frame Q.norm_n E]
        simp only [E, inner_add_left, inner_smul_left, hQnn, inner_J_self, inner_self_J,
          inner_J_J, RCLike.conj_to_real]
        have hε : ε ^ 2 = 1 := by simp only [ε]; split_ifs <;> norm_num
        nlinarith
      rw [← abs_of_nonneg (norm_nonneg E), ← abs_of_pos hρ]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).1 this |>.le
  have hEnorm : ‖E‖ ≤ kRho := (mem_chord.1 hEchord).2
  have hc_eq : c = Q.mid • Q.n + tc • J Q.n := Plank.eq_of_mem_centerLine hcQ
  have hEc : E - c = (ε * b0 - tc) • J Q.n := by
    rw [hc_eq]; simp only [E]; rw [sub_smul]; abel
  have hgap : b0 ≤ |ε * b0 - tc| := by
    simp only [ε]
    split_ifs with h
    · rw [abs_of_nonpos (by nlinarith)]; linarith
    · push_neg at h; rw [abs_of_pos (by nlinarith)]; linarith
  set H0 := inner ℝ (E - c) n
  have hH0 : H0 = (ε * b0 - tc) * inner ℝ (J Q.n) n := by
    simp only [H0]; rw [hEc, inner_smul_left, RCLike.conj_to_real]
  have hJQ : |inner ℝ (J Q.n) n| = s := inner_J_comm_abs _ _
  have hH0abs : b0 * s ≤ |H0| := by
    rw [hH0, abs_mul, hJQ]; exact mul_le_mul_of_nonneg_right hgap (abs_nonneg _)
  have hH0pos : 0 < |H0| := lt_of_lt_of_le (mul_pos (by linarith) hs) hH0abs
  set σ : ℝ := if 0 < H0 then 1 else -1
  have hσH : σ * H0 = |H0| := by
    simp only [σ]; split_ifs with h
    · rw [abs_of_pos h, one_mul]
    · push_neg at h; rw [abs_of_nonpos h]; ring
  have hσsq : σ * σ = 1 := by simp only [σ]; split_ifs <;> norm_num
  refine ⟨σ, by simp only [σ]; split_ifs <;> simp, fun u v hu hv hvs => ?_⟩
  set y := P.mid • n + u • e + (σ * v) • n
  set lam := v / |H0|
  have hlam0 : 0 ≤ lam := div_nonneg hv hH0pos.le
  have hlam1 : lam ≤ 1 / 6 := by
    rw [div_le_iff₀ hH0pos]
    have : 11 / 100 * kRho * s ≤ 1 / 6 * (b0 * s) := by nlinarith
    linarith
  have hlamH : lam * H0 = σ * v := by
    have hH0eq : H0 = σ * |H0| := by rw [← hσH, ← mul_assoc, hσsq, one_mul]
    calc lam * H0 = v / |H0| * (σ * |H0|) := by rw [← hH0eq]
      _ = σ * v := by field_simp
  set z : Plane := (1 - lam)⁻¹ • (y - lam • E)
  have hyz : y = lam • E + (1 - lam) • z := by
    simp only [z]; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]; abel
  have hEn : inner ℝ E n = P.mid + H0 := by
    simp only [H0]; rw [inner_sub_left, Plank.mem_centerLine.1 hcP]; ring
  have hyn : inner ℝ y n = P.mid + σ * v := by
    simp only [y, inner_add_left, inner_smul_left, hnn, hen, RCLike.conj_to_real]; ring
  have hye : inner ℝ y e = u := by
    simp only [y, inner_add_left, inner_smul_left, hne, hee, RCLike.conj_to_real]; ring
  have hzn : inner ℝ z n = P.mid := by
    simp only [z, inner_smul_left, inner_sub_left, hyn, hEn, RCLike.conj_to_real]
    rw [mul_add, hlamH]
    have h1l : 1 - lam ≠ 0 := by linarith
    field_simp
    ring
  have hEe : |inner ℝ E e| ≤ kRho := by
    have := abs_real_inner_le_norm E e
    rw [norm_J, P.norm_n, mul_one] at this; linarith
  have hze : |inner ℝ z e| ≤ 92 / 100 * kRho := by
    simp only [z, inner_smul_left, inner_sub_left, hye, RCLike.conj_to_real]
    rw [abs_mul, abs_inv, abs_of_pos (by linarith : (0 : ℝ) < 1 - lam)]
    rw [inv_mul_le_iff₀ (by linarith)]
    calc |u - lam * inner ℝ E e| ≤ |u| + lam * |inner ℝ E e| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg hlam0]
      _ ≤ 3 / 5 * kRho + lam * kRho := add_le_add hu (mul_le_mul_of_nonneg_left hEe hlam0)
      _ ≤ (1 - lam) * (92 / 100 * kRho) := by
          linarith [mul_le_mul_of_nonneg_right hlam1 hρ.le]
  have hzchord : z ∈ chord P := by
    rw [mem_chord]
    refine ⟨hzn, ?_⟩
    have h1 : ‖z‖ ^ 2 = P.mid ^ 2 + inner ℝ z e ^ 2 := by
      rw [norm_sq_frame P.norm_n z, hzn]
    have h2 : P.mid ^ 2 ≤ (7 / 100 * kRho) ^ 2 := by rw [← sq_abs]; gcongr
    have h3 : inner ℝ z e ^ 2 ≤ (92 / 100 * kRho) ^ 2 := by rw [← sq_abs]; gcongr
    have h4 : (7 / 100 * kRho) ^ 2 + (92 / 100 * kRho) ^ 2 ≤ kRho ^ 2 := by
      have : 0 ≤ kRho ^ 2 := sq_nonneg _
      ring_nf; linarith
    have : ‖z‖ ^ 2 ≤ kRho ^ 2 := by rw [h1]; linarith
    exact (sq_le_sq₀ (norm_nonneg z) hρ.le).mp this
  rw [hyz]
  exact convex_convexHull ℝ _ (chord_subset_hull_right P Q hEchord)
    (chord_subset_hull_left P Q hzchord) hlam0 (by linarith) (by ring)
end Annulus
