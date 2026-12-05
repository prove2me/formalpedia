-- Prove2me | solution 1 for SubSuperStoch.AsyncTrack.theorem_2_4_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T12:25:33.648342+00:00
-- url     : https://prove2.me/submissions/ed39e632-3c59-4141-9bdf-ee26a5f24fbf

import Mathlib
import Definitions.hex_f6.hex_bd.Def_SubSuperStoch_AsyncTrack_Matrix

open SubSuperStoch.AsyncTrack Matrix

lemma ss242_prodFrom_succ {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (a m : ℕ) :
    prodFrom F a (m + 1) = F (a + m) * prodFrom F a m := by
  simp [prodFrom, List.range_succ]

lemma ss242_step {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n) :
    rowSum G i - (G *ᵥ v) i = ∑ j, G i j * (1 - v j) := by
  simp [rowSum, mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]

lemma ss242_drop {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (v : Fin n → ℝ) (hv : ∀ j, v j ≤ 1) (i k : Fin n) :
    G i k * (1 - v k) ≤ rowSum G i - (G *ᵥ v) i := by
  rw [ss242_step]
  exact Finset.single_le_sum (f := fun j => G i j * (1 - v j))
    (fun j _ => mul_nonneg (hG i j) (by linarith [hv j])) (Finset.mem_univ k)

lemma ss242_le {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hG : ∀ i j, 0 ≤ G i j)
    (v : Fin n → ℝ) (hv : ∀ j, v j ≤ 1) (i : Fin n) :
    (G *ᵥ v) i ≤ rowSum G i := by
  have := ss242_step G v i
  have : 0 ≤ ∑ j, G i j * (1 - v j) :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hG i j) (by linarith [hv j]))
  linarith

theorem solution {n : ℕ} (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (q : ℕ)
    (hF : ∀ s, 1 ≤ s → s ≤ q → SubSuperStoch.AsyncTrack.IsSubStochastic (F s))
    (hdiag : ∀ s, 1 ≤ s → s ≤ q → ∀ i, 0 < F s i i)
    (hfeed : ∀ i₂, ∃ i₁ s₁ s₂, 1 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ q ∧
      SubSuperStoch.AsyncTrack.rowSum (F s₁) i₁ < 1 ∧ 0 < F s₂ i₂ i₁) :
    SubSuperStoch.AsyncTrack.normInf (SubSuperStoch.AsyncTrack.prodFrom F 1 q) < 1 ∧
      ∀ μ ∈ SubSuperStoch.AsyncTrack.specC (SubSuperStoch.AsyncTrack.prodFrom F 1 q),
        ‖μ‖ < 1 := by
  set w : ℕ → Fin n → ℝ := fun m => prodFrom F 1 m *ᵥ (fun _ => 1) with hw_def
  have hw : ∀ m, w (m + 1) = F (m + 1) *ᵥ w m := by
    intro m
    simp only [hw_def, ss242_prodFrom_succ, ← mulVec_mulVec, add_comm 1 m]
  -- nonnegativity of the partial products
  have hP : ∀ m, m ≤ q → ∀ i j, 0 ≤ prodFrom F 1 m i j := by
    intro m
    induction m with
    | zero => intro _ i j; simp [prodFrom, one_apply]; split_ifs <;> norm_num
    | succ m ih =>
      intro hm i j
      rw [ss242_prodFrom_succ, add_comm 1 m, mul_apply]
      exact Finset.sum_nonneg (fun k _ =>
        mul_nonneg ((hF (m + 1) (by omega) hm).1 i k) (ih (by omega) k j))
  have hw0 : ∀ m, m ≤ q → ∀ i, 0 ≤ w m i := by
    intro m hm i
    simp only [hw_def, mulVec, dotProduct, mul_one]
    exact Finset.sum_nonneg (fun j _ => hP m hm i j)
  have hw1 : ∀ m, m ≤ q → ∀ i, w m i ≤ 1 := by
    intro m
    induction m with
    | zero => intro _ i; simp [hw_def, prodFrom]
    | succ m ih =>
      intro hm i
      rw [hw]
      have hs := hF (m + 1) (by omega) hm
      exact (ss242_le _ hs.1 _ (ih (by omega)) i).trans (hs.2 i)
  -- a deficit persists
  have hpers : ∀ i m, m ≤ q → w m i < 1 → ∀ d, m + d ≤ q → w (m + d) i < 1 := by
    intro i m _ hlt d
    induction d with
    | zero => intro _; simpa using hlt
    | succ d ih =>
      intro hd
      rw [← add_assoc, hw]
      have hs := hF (m + d + 1) (by omega) hd
      have h1 := ss242_drop _ hs.1 (w (m + d)) (hw1 (m + d) (by omega)) i i
      have h2 := hdiag (m + d + 1) (by omega) hd i
      have h3 := ih (by omega)
      have h4 := hs.2 i
      nlinarith
  have hwq : ∀ i, w q i < 1 := by
    intro i₂
    obtain ⟨i₁, s₁, s₂, h1, h12, h2q, hrow, hpos⟩ := hfeed i₂
    have hA : w s₁ i₁ < 1 := by
      obtain ⟨t, rfl⟩ : ∃ t, s₁ = t + 1 := ⟨s₁ - 1, by omega⟩
      rw [hw]
      have hs := hF (t + 1) h1 (by omega)
      exact (ss242_le _ hs.1 _ (hw1 t (by omega)) i₁).trans_lt hrow
    obtain ⟨t, rfl⟩ : ∃ t, s₂ = t + 1 := ⟨s₂ - 1, by omega⟩
    have hB : w t i₁ < 1 := by
      have := hpers i₁ s₁ (by omega) hA (t - s₁) (by omega)
      rwa [show s₁ + (t - s₁) = t by omega] at this
    have hC : w (t + 1) i₂ < 1 := by
      rw [hw]
      have hs := hF (t + 1) (by omega) h2q
      have := ss242_drop _ hs.1 _ (hw1 t (by omega)) i₂ i₁
      nlinarith [hs.2 i₂]
    have := hpers i₂ (t + 1) h2q hC (q - (t + 1)) (by omega)
    rwa [show t + 1 + (q - (t + 1)) = q by omega] at this
  have hrowP : ∀ i, ∑ j, |prodFrom F 1 q i j| = w q i := by
    intro i
    simp only [hw_def, mulVec, dotProduct, mul_one]
    exact Finset.sum_congr rfl (fun j _ => abs_of_nonneg (hP q le_rfl i j))
  constructor
  · rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · simp [normInf, Real.iSup_of_isEmpty]
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => w q i)
        Finset.univ_nonempty
      unfold normInf
      refine lt_of_le_of_lt (ciSup_le fun i => ?_) (hwq i₀)
      rw [hrowP]; exact hi₀ i (Finset.mem_univ _)
  · intro μ hμ
    set A : Matrix (Fin n) (Fin n) ℂ := (prodFrom F 1 q).map (algebraMap ℝ ℂ) with hA
    have hμ' : μ ∈ spectrum ℂ A.toLin' := by rw [Matrix.spectrum_toLin']; exact hμ
    obtain ⟨v, hv⟩ := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr hμ').exists_hasEigenvector
    have hAv : A *ᵥ v = μ • v := by
      have := hv.apply_eq_smul
      simpa [Matrix.toLin'_apply] using this
    have hvne : v ≠ 0 := hv.2
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
      (Finset.univ_nonempty_iff.mpr ⟨(Function.ne_iff.mp hvne).choose⟩)
    have hvpos : 0 < ‖v i₀‖ := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hvne
      exact lt_of_lt_of_le (norm_pos_iff.mpr hj) (hi₀ j (Finset.mem_univ _))
    have key : ‖μ‖ * ‖v i₀‖ ≤ w q i₀ * ‖v i₀‖ := by
      have e : μ * v i₀ = ∑ j, (prodFrom F 1 q i₀ j : ℂ) * v j := by
        have := congrFun hAv i₀
        simp [hA, mulVec, dotProduct] at this
        rw [← this]
      rw [← norm_mul, e]
      have hw' : w q i₀ = ∑ j, prodFrom F 1 q i₀ j := by
        simp [hw_def, mulVec, dotProduct]
      rw [hw', Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP q le_rfl i₀ j)]
      exact mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ _)) (hP q le_rfl i₀ j)
    have := hwq i₀
    nlinarith
