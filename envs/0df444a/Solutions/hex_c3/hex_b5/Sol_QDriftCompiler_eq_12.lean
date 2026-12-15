-- Prove2me | solution 1 for QDriftCompiler.eq_12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T13:21:15.938607+00:00
-- url     : https://prove2.me/submissions/0b1758c6-4907-492f-ae7d-4e4b592da5ca

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

open QDriftCompiler

lemma qd_exp_neg {d : ℕ} (H : Op d) (hH : H.IsHermitian) (τ : ℝ) :
    NormedSpace.exp ((-((τ : ℂ) * Complex.I)) • H) =
      (NormedSpace.exp (((τ : ℂ) * Complex.I) • H))ᴴ := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 1
  simp

lemma qd_channel_apply {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d)
    (hHerm : ∀ j, (Hs j).IsHermitian) (τ : ℝ) (X : Op d) :
    qdriftChannel h Hs τ X = ∑ k, (((h k / lam h : ℝ)) : ℂ) •
      (NormedSpace.exp (((τ : ℂ) * Complex.I) • Hs k) * X *
        (NormedSpace.exp (((τ : ℂ) * Complex.I) • Hs k))ᴴ) := by
  simp only [qdriftChannel, expConj, conjMap, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, qd_exp_neg _ (hHerm _), mul_assoc]

lemma qd_circuit_snoc {d L M : ℕ} (Hs : Fin L → Op d) (τ : ℝ) (j : Fin M → Fin L) (k : Fin L) :
    circuit Hs τ (Fin.snoc j k : Fin (M + 1) → Fin L) =
      NormedSpace.exp (((τ : ℂ) * Complex.I) • Hs k) * circuit Hs τ j := by
  simp only [circuit, List.ofFn_succ, List.prod_cons, Fin.rev_zero, Fin.snoc_last, Fin.rev_succ,
    Fin.snoc_castSucc]

lemma qd_seqProb_snoc {L M : ℕ} (h : Fin L → ℝ) (j : Fin M → Fin L) (k : Fin L) :
    seqProb h (Fin.snoc j k : Fin (M + 1) → Fin L) = h k / lam h * seqProb h j := by
  simp only [seqProb, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, pow_succ]
  ring

lemma qd_pow_apply {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d)
    (hHerm : ∀ j, (Hs j).IsHermitian) (τ : ℝ) (ρ : Op d) (M : ℕ) :
    (qdriftChannel h Hs τ ^ M) ρ =
      ∑ j : Fin M → Fin L, ((seqProb h j : ℝ) : ℂ) • (circuit Hs τ j * ρ * (circuit Hs τ j)ᴴ) := by
  induction M with
  | zero => simp [seqProb, circuit]
  | succ M ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_sum]
    rw [← (Fin.snocEquiv (fun _ => Fin L)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, qd_channel_apply h Hs hHerm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, qd_circuit_snoc, qd_seqProb_snoc, smul_smul,
      Matrix.conjTranspose_mul, mul_assoc]
    congr 1
    push_cast
    ring

theorem solution {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : 1 ≤ N) (ρ : Op d) :
    (qdriftChannel h Hs (lam h * t / N) ^ N) ρ =
        ∑ j : Fin N → Fin L, ((seqProb h j : ℝ) : ℂ) •
          (circuit Hs (lam h * t / N) j * ρ * (circuit Hs (lam h * t / N) j)ᴴ) ∧
      ∑ j : Fin N → Fin L, seqProb h j = 1 := by
  refine ⟨qd_pow_apply h Hs hHerm _ ρ N, ?_⟩
  have hlam : 0 < lam h := Finset.sum_pos (fun j _ => hh j) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  simp only [seqProb, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun _ : Fin N => h), ← lam, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← mul_pow, inv_mul_cancel₀ hlam.ne', one_pow]
