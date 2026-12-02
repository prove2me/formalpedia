-- Prove2me | solution 1 for EuclidDiamStream.lemma_3_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:34:03.925587+00:00
-- url     : https://prove2.me/submissions/f0aa164d-c826-4ed2-971b-a005168046dd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_61.hex_2e.Def_EuclidDiamStream_IsBallSubspaceEvading
import Theorems.hex_24.hex_c0.Thm_EuclidDiamStream_rank_band_bound
import Theorems.hex_86.hex_f7.Thm_EuclidDiamStream_lemma_3_7
import Theorems.hex_d7.hex_c8.Thm_EuclidDiamStream_lemma_3_8

section
open scoped Matrix.Norms.L2Operator

namespace EuclidDiamStream.Dev.Main34

open EuclidDiamStream

lemma mem_ball_self {d : ℕ} (x : Cube d) (τ : ℕ) : x ∈ (↑(hamBall x τ) : Set (Cube d)) :=
  by
  rw [Finset.mem_coe, hamBall, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by simp [ham]⟩

lemma hpos (δ : ℝ) (hδ' : δ < 1 / 2) (d : ℕ) : (0 : ℝ) < (1 - δ) * 4 ^ d := by
  have : (0:ℝ) < 1 - δ := by linarith
  positivity

lemma tau_lt (δ : ℝ) (hδ' : δ < 1 / 2) (d τ s : ℕ) (f : Cube d → (Fin s → ℝ))
    (hf : IsBallSubspaceEvading δ τ f) : τ < d := by
  by_contra h
  push_neg at h
  unfold IsBallSubspaceEvading at hf
  have h0 := hpos δ hδ' d
  classical
  have : ((Finset.univ : Finset (Cube d × Cube d)).filter
      (fun p => f p.2 ∉ Submodule.span ℝ (f '' (↑(hamBall p.1 τ) : Set (Cube d))))) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p _ hp
    apply hp
    apply Submodule.subset_span
    refine ⟨p.2, ?_, rfl⟩
    rw [Finset.mem_coe, hamBall, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold ham
    have h5 := hammingDist_le_card_fintype (x := p.1) (y := p.2)
    simp only [Fintype.card_fin] at h5
    omega
  rw [this] at hf
  simp at hf
  linarith

lemma s_ge_two (δ : ℝ) (hδ' : δ < 1 / 2) (d τ s : ℕ) (f : Cube d → (Fin s → ℝ))
    (hf : IsBallSubspaceEvading δ τ f) : 2 ≤ s := by
  by_contra h
  push_neg at h
  unfold IsBallSubspaceEvading at hf
  have h0 := hpos δ hδ' d
  classical
  have hs : s = 0 ∨ s = 1 := by omega
  rcases hs with rfl | rfl
  · have : ((Finset.univ : Finset (Cube d × Cube d)).filter
      (fun p => f p.2 ∉ Submodule.span ℝ (f '' (↑(hamBall p.1 τ) : Set (Cube d))))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      apply hp
      rw [Subsingleton.elim (f p.2) 0]
      exact zero_mem _
    rw [this] at hf
    simp at hf
    linarith
  · set Z : Finset (Cube d) := Finset.univ.filter (fun z => f z = 0) with hZ
    have hsub : ((Finset.univ : Finset (Cube d × Cube d)).filter
      (fun p => f p.2 ∉ Submodule.span ℝ (f '' (↑(hamBall p.1 τ) : Set (Cube d))))) ⊆
        Z ×ˢ Zᶜ := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hx : f p.1 = 0 := by
        by_contra hx
        apply hp
        have hmem : f p.1 ∈ Submodule.span ℝ (f '' (↑(hamBall p.1 τ) : Set (Cube d))) :=
          Submodule.subset_span ⟨p.1, mem_ball_self _ _, rfl⟩
        have hx0 : f p.1 0 ≠ 0 := fun h0 =>
          hx (funext fun j => by rw [Subsingleton.elim j 0]; simpa using h0)
        have : f p.2 = (f p.2 0 / f p.1 0) • f p.1 := by
          funext i
          rw [Subsingleton.elim i 0]
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp
        rw [this]
        exact Submodule.smul_mem _ _ hmem
      have hy : f p.2 ≠ 0 := fun h0 => hp (h0 ▸ zero_mem _)
      simp [Z, hx, hy]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_product] at hc
    have hsum := Finset.card_add_card_compl Z
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
    have hsumR : ((Z.card : ℕ) : ℝ) + (Zᶜ.card : ℝ) = 2 ^ d := by exact_mod_cast hsum
    have hcR : (((Finset.univ : Finset (Cube d × Cube d)).filter
      (fun p => f p.2 ∉ Submodule.span ℝ (f '' (↑(hamBall p.1 τ) : Set (Cube d))))).card : ℝ)
        ≤ (Z.card : ℝ) * (Zᶜ.card : ℝ) := by exact_mod_cast hc
    have h4 : (4:ℝ) ^ d = ((2:ℝ) ^ d) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hN : (0:ℝ) < ((2:ℝ) ^ d) ^ 2 := by positivity
    rw [h4] at hf
    nlinarith [sq_nonneg ((Z.card : ℝ) - (Zᶜ.card : ℝ)), mul_pos (show (0:ℝ) < 1/2 - δ by linarith) hN]

lemma real_part (r κ' u s : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hk : 0 < κ') (hu : 0 ≤ u)
    (hs : 2 ≤ s) (h : r ^ 2 * Real.exp (κ' * u) ≤ s ^ 2) :
    Real.exp ((κ' / 4 * min 1 (Real.log 2 / -Real.log r)) * u) ≤ s := by
  have hL : 0 < -Real.log r := by
    have := Real.log_neg hr0 hr1
    linarith
  have hm1 : min 1 (Real.log 2 / -Real.log r) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (Real.log 2 / -Real.log r) ≤ Real.log 2 / -Real.log r := min_le_right _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm0 : 0 ≤ min 1 (Real.log 2 / -Real.log r) := le_min (by norm_num) (by positivity)
  by_cases hcase : -Real.log r ≤ κ' * u / 4
  · -- Case A
    have hE : 1 / r ≤ Real.exp (κ' * u / 4) := by
      have : Real.exp (-Real.log r) = 1 / r := by
        rw [Real.exp_neg, Real.exp_log hr0]; simp
      rw [← this]; exact Real.exp_le_exp.mpr hcase
    have hE' : 1 ≤ r * Real.exp (κ' * u / 4) := by
      have := mul_le_mul_of_nonneg_left hE hr0.le
      rwa [mul_one_div_cancel hr0.ne'] at this
    have he0 : 0 < Real.exp (κ' * u / 4) := Real.exp_pos _
    have hexp : Real.exp (κ' * u) = (Real.exp (κ' * u / 4)) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hsr : r * Real.exp (κ' * u / 2) ≤ s := by
      apply abs_le_of_sq_le_sq' _ (by linarith) |>.2
      have : Real.exp (κ' * u / 2) = (Real.exp (κ' * u / 4)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      calc (r * Real.exp (κ' * u / 2)) ^ 2 = r ^ 2 * Real.exp (κ' * u) := by
            rw [mul_pow, hexp, this]; ring
        _ ≤ s ^ 2 := h
    have h2 : Real.exp (κ' * u / 2) = (Real.exp (κ' * u / 4)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have : Real.exp (κ' * u / 4) ≤ s := by
      rw [h2] at hsr
      nlinarith
    refine le_trans (Real.exp_le_exp.mpr ?_) this
    have : κ' / 4 * min 1 (Real.log 2 / -Real.log r) * u ≤ κ' / 4 * 1 * u := by
      have : 0 ≤ κ' / 4 * u := by positivity
      nlinarith
    linarith
  · push_neg at hcase
    have : (κ' / 4 * min 1 (Real.log 2 / -Real.log r)) * u ≤ Real.log 2 := by
      have e1 : (κ' / 4 * min 1 (Real.log 2 / -Real.log r)) * u =
          min 1 (Real.log 2 / -Real.log r) * (κ' * u / 4) := by ring
      rw [e1]
      calc min 1 (Real.log 2 / -Real.log r) * (κ' * u / 4)
          ≤ (Real.log 2 / -Real.log r) * (-Real.log r) :=
            mul_le_mul hm2 hcase.le (by positivity) (by positivity)
        _ = Real.log 2 := div_mul_cancel₀ _ hL.ne'
    calc _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr this
      _ = 2 := Real.exp_log (by norm_num)
      _ ≤ s := hs

end EuclidDiamStream.Dev.Main34

theorem EuclidDiamStream.chk_lemma_3_4 (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (d τ s : ℕ) (f : Cube d → (Fin s → ℝ)), IsBallSubspaceEvading δ τ f →
      Real.exp (κ * (τ : ℝ) ^ 2 / (d : ℝ)) ≤ (s : ℝ) := by
  open EuclidDiamStream EuclidDiamStream.Dev.Main34 in
  obtain ⟨κ', hκ', h38⟩ := lemma_3_8
  set c : ℝ := Real.sqrt (1 - 2 * δ) / 2 with hc
  have hc0 : 0 < c := by
    have : 0 < Real.sqrt (1 - 2 * δ) := Real.sqrt_pos.mpr (by linarith)
    rw [hc]; positivity
  have hc1 : c < 1 := by
    have : Real.sqrt (1 - 2 * δ) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    rw [hc]; linarith
  set r : ℝ := Real.sqrt c with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hc0
  have hr1 : r < 1 := by rw [hr]; exact (Real.sqrt_lt' one_pos).mpr (by linarith)
  have hr2 : r ^ 2 = c := Real.sq_sqrt hc0.le
  have hL : 0 < -Real.log r := by
    have := Real.log_neg hr0 hr1
    linarith
  refine ⟨κ' / 4 * min 1 (Real.log 2 / -Real.log r), ?_, ?_⟩
  · have : 0 < min 1 (Real.log 2 / -Real.log r) :=
      lt_min one_pos (div_pos (Real.log_pos (by norm_num)) hL)
    positivity
  intro d τ s f hf
  have hτ := Dev.Main34.tau_lt δ hδ' d τ s f hf
  have hs2 := Dev.Main34.s_ge_two δ hδ' d τ s f hf
  obtain ⟨q, hqd, hqb, hq0⟩ := h38 d τ hτ.le
  have hq0' : -1 < q.eval 0 := by
    have : 0 < Real.exp (κ' * (τ : ℝ) ^ 2 / (d : ℝ)) := Real.exp_pos _
    linarith
  obtain ⟨M, hM1, hM2⟩ := lemma_3_7 d τ q hqd hqb hq0'
  have hrb := rank_band_bound δ hδ hδ' d τ s f hf M hM1
  have hd : (0:ℝ) < 2 ^ d := by positivity
  have hq1 : 0 < 1 + q.eval 0 := by linarith
  have h1 : c * 2 ^ d ≤ (s:ℝ) ^ 2 * (2 ^ d / (1 + q.eval 0)) :=
    hrb.trans (mul_le_mul_of_nonneg_left hM2 (by positivity))
  have h2 : c * (1 + q.eval 0) ≤ (s:ℝ) ^ 2 := by
    have : c * 2 ^ d * (1 + q.eval 0) ≤ (s:ℝ) ^ 2 * 2 ^ d := by
      have := mul_le_mul_of_nonneg_right h1 hq1.le
      calc c * 2 ^ d * (1 + q.eval 0) ≤ (s:ℝ) ^ 2 * (2 ^ d / (1 + q.eval 0)) * (1 + q.eval 0) := this
        _ = (s:ℝ) ^ 2 * 2 ^ d := by field_simp
    nlinarith
  have hu : 0 ≤ (τ : ℝ) ^ 2 / (d : ℝ) := by positivity
  have h3 : r ^ 2 * Real.exp (κ' * ((τ : ℝ) ^ 2 / (d : ℝ))) ≤ (s : ℝ) ^ 2 := by
    rw [hr2, ← mul_div_assoc]
    have : 1 ≤ q.eval 0 := by
      have : 1 ≤ Real.exp (κ' * (τ : ℝ) ^ 2 / (d : ℝ)) := by
        apply Real.one_le_exp; positivity
      linarith
    nlinarith
  have := Dev.Main34.real_part r κ' _ s hr0 hr1 hκ' hu (by exact_mod_cast hs2) h3
  convert this using 2
  ring
end
theorem solution : type_of% @EuclidDiamStream.chk_lemma_3_4 := @EuclidDiamStream.chk_lemma_3_4
