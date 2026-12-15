-- Prove2me | solution 1 for QKPSDP.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:49:21.388279+00:00
-- url     : https://prove2.me/submissions/79b08fec-2e4c-474e-845b-222f8fcab739

import Mathlib
import Definitions.hex_b6.hex_8b.Def_QKPSDP_Assumption1
import Definitions.hex_ca.hex_4b.Def_QKPSDP_N
import Definitions.hex_33.hex_47.Def_QKPSDP_obj29
import Definitions.hex_c9.hex_58.Def_QKPSDP_con29

open Matrix

namespace QKPSDP_A2

lemma trace_mul_vecMulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) :
    (M * (vecMulVec u u)ᵀ).trace = u ⬝ᵥ M *ᵥ u := by
  simp only [trace, diag, mul_apply, transpose_apply, vecMulVec_apply, dotProduct, mulVec,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma exists_X {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n → ℝ)
    (hu : 0 < u ⬝ᵥ M *ᵥ u) (hw : w ⬝ᵥ M *ᵥ w < 0) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, X.PosDef ∧ (M * Xᵀ).trace = 0 ∧ X.trace = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set T := M.trace
  set p := max 0 (-T) / (u ⬝ᵥ M *ᵥ u)
  set q := max 0 T / (-(w ⬝ᵥ M *ᵥ w))
  have hp : 0 ≤ p := div_nonneg (le_max_left _ _) hu.le
  have hq : 0 ≤ q := div_nonneg (le_max_left _ _) (by linarith)
  set X0 : Matrix (Fin n) (Fin n) ℝ := 1 + p • vecMulVec u u + q • vecMulVec w w
  have hX0 : X0.PosDef := by
    have h1 : (p • vecMulVec u u).PosSemidef := by
      simpa using (posSemidef_vecMulVec_self_star u).smul hp
    have h2 : (q • vecMulVec w w).PosSemidef := by
      simpa using (posSemidef_vecMulVec_self_star w).smul hq
    exact (PosDef.one.add_posSemidef h1).add_posSemidef h2
  have htr : 0 < X0.trace := hX0.trace_pos
  have hM0 : (M * X0ᵀ).trace = 0 := by
    have e1 : p * (u ⬝ᵥ M *ᵥ u) = max 0 (-T) := div_mul_cancel₀ _ hu.ne'
    have e2 : q * (w ⬝ᵥ M *ᵥ w) = - max 0 T := by
      simp only [q]; field_simp; rw [mul_div_assoc, div_self hw.ne, mul_one]
    simp only [X0, transpose_add, transpose_smul, transpose_one, mul_add, Matrix.mul_smul,
      trace_add, trace_smul, mul_one, trace_mul_vecMulVec, smul_eq_mul, e1, e2]
    rcases le_total 0 T with h | h
    · rw [max_eq_left (by linarith : -T ≤ 0), max_eq_right h]; ring
    · rw [max_eq_right (by linarith : 0 ≤ -T), max_eq_left h]; ring
  refine ⟨(X0.trace)⁻¹ • X0, hX0.smul (inv_pos.mpr htr), ?_, ?_⟩
  · rw [transpose_smul, Matrix.mul_smul, trace_smul, hM0, smul_zero]
  · rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.ne']

lemma single_quad {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Pi.single i 1 ⬝ᵥ M *ᵥ Pi.single i 1 = M i i := by
  simp [mulVec_single, single_dotProduct]

lemma exists_beta {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    ∃ β : ℝ, (A - β • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
  set c := ∑ i, ∑ j, |A i j|
  refine ⟨-(c + 1), ?_⟩
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · exact hA.sub (isHermitian_one.smul (show IsSelfAdjoint _ from rfl))
  · have hsq : ∀ i, x i * x i ≤ x ⬝ᵥ x := fun i =>
      Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have hS : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      exact lt_of_lt_of_le (mul_self_pos.mpr hi) (hsq i)
    have hb : ∀ i j, |x i * A i j * x j| ≤ |A i j| * (x ⬝ᵥ x) := by
      intro i j
      rw [abs_mul, abs_mul, mul_comm |x i|, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have h1 := hsq i
      have h2 := hsq j
      nlinarith [sq_nonneg (|x i| - |x j|), abs_mul_abs_self (x i), abs_mul_abs_self (x j)]
    have hq : -(c * (x ⬝ᵥ x)) ≤ x ⬝ᵥ A *ᵥ x := by
      have e : x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, x i * A i j * x j := by
        simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
      have e2 : -(c * (x ⬝ᵥ x)) = ∑ i, ∑ j, -(|A i j| * (x ⬝ᵥ x)) := by
        simp [c, Finset.sum_mul]
      rw [e, e2]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (abs_le.mp (hb i j)).1
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    nlinarith

lemma quad_con29 {n : ℕ} (a : Fin n → ℝ) (τ : ℝ) (v x : Fin n → ℝ) :
    x ⬝ᵥ QKPSDP.con29 a τ v *ᵥ x
      = (a ⬝ᵥ x) ^ 2 - QKPSDP.sigmaV v * τ * ∑ i, a i * QKPSDP.dvec v i * x i ^ 2 := by
  simp only [QKPSDP.con29, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  have e1 : x ⬝ᵥ vecMulVec a a *ᵥ x = (a ⬝ᵥ x) ^ 2 := by
    simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum]
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : x ⬝ᵥ diagonal (a * QKPSDP.dvec v) *ᵥ x
      = ∑ i, a i * QKPSDP.dvec v i * x i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Pi.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, mul_assoc]

lemma isHermitian_obj29 {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsSymm)
    (v : Fin n → ℝ) : (QKPSDP.obj29 C v).IsHermitian := by
  unfold QKPSDP.obj29
  refine IsHermitian.sub ?_ hC
  exact (isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)).smul (IsSelfAdjoint.all _)

end QKPSDP_A2

open QKPSDP QKPSDP_A2 in
theorem solution {n r : ℕ} [NeZero r] (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsSymm)
    (a : Fin n → ℝ) (τ : ℝ) (ha : Assumption1 a τ) (v : Fin n → ℝ)
    (hv : ∀ i, v i = 0 ∨ v i = 1) (hN : vecMulVec v (e1 r) ∈ N a τ) :
    (∃ X : Matrix (Fin n) (Fin n) ℝ,
        X.PosDef ∧ (con29 a τ v * Xᵀ).trace = 0 ∧ X.trace = 1) ∧
      (∃ α β : ℝ, (obj29 C v - α • con29 a τ v - β • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef) := by
  obtain ⟨hn, hai, hsum⟩ := ha
  refine ⟨?_, ⟨0, by simpa using exists_beta _ (isHermitian_obj29 C hC v)⟩⟩
  have hn0 : 0 < n := by omega
  have hτ : 0 < τ := (hai ⟨0, hn0⟩).1.trans (hai ⟨0, hn0⟩).2
  have hsing : ∀ i, (a ⬝ᵥ Pi.single i 1) = a i ∧
      ∑ k, a k * dvec v k * (Pi.single i (1 : ℝ) : Fin n → ℝ) k ^ 2 = a i * dvec v i := by
    intro i
    refine ⟨by simp, ?_⟩
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, hk]) (by simp)]
    simp
  by_cases hv0 : v = 0
  · subst hv0
    have hs : sigmaV (0 : Fin n → ℝ) = -1 := by simp [sigmaV]
    have hd : ∀ i, dvec (0 : Fin n → ℝ) i = -1 := fun i => by simp [dvec]
    refine exists_X hn0 _ (fun _ => 1) (Pi.single ⟨0, hn0⟩ 1) ?_ ?_
    · rw [quad_con29, hs]
      simp only [hd, dotProduct, mul_one, one_pow]
      have : ∑ i, a i * -1 = -∑ i, a i := by simp
      rw [this]
      nlinarith
    · rw [quad_con29, hs, (hsing _).1, (hsing _).2, hd]
      have := hai ⟨0, hn0⟩
      nlinarith
  · have hav : a ⬝ᵥ v = τ := by
      rcases hN with h0 | ⟨v', _, hav', heq⟩
      · exfalso; apply hv0; funext i
        have := congrFun (congrFun (Set.mem_singleton_iff.mp h0) i) 0
        simpa [vecMulVec_apply, e1] using this
      · have : v = v' := by
          funext i
          simpa [vecMulVec_apply, e1] using congrFun (congrFun heq i) 0
        rw [this, hav']
    have hs : sigmaV v = 1 := by simp [sigmaV, hv0]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
    have hi1 : v i = 1 := (hv i).resolve_left hi
    obtain ⟨j, hj⟩ : ∃ j, v j = 0 := by
      by_contra hne
      push_neg at hne
      have : v = fun _ => 1 := funext fun k => (hv k).resolve_left (hne k)
      rw [this] at hav
      simp [dotProduct] at hav
      linarith
    refine exists_X hn0 _ (Pi.single j 1) (Pi.single i 1) ?_ ?_
    · rw [quad_con29, hs, (hsing _).1, (hsing _).2]
      simp only [dvec, hj]
      have := hai j
      nlinarith
    · rw [quad_con29, hs, (hsing _).1, (hsing _).2]
      simp only [dvec, hi1]
      have := hai i
      nlinarith
