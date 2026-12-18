-- Prove2me | solution 1 for QMAQCMASpecForr.lemma_12_11
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:37:11.563481+00:00
-- url     : https://prove2.me/submissions/9aee411a-d12e-4504-af19-e0dd06af8a49
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_fe.hex_c5.Def_QMAQCMASpecForr_Poly
import Theorems.hex_66.hex_f0.Thm_QMAQCMASpecForr_claim_12_12
import Theorems.hex_20.hex_77.Thm_QMAQCMASpecForr_claim_12_13

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
open Matrix Classical

namespace Lemma1211Proof

lemma opNorm_eq {m k : Type} [Fintype m] [Fintype k] [DecidableEq k] (A : Matrix m k ℂ) :
    QMAQCMASpecForr.opNorm A = ‖A‖ := rfl

lemma natDegree_taylorPoly_le (d : ℕ) : (taylorPoly d).natDegree ≤ d := by
  unfold taylorPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
  have := Finset.mem_range.mp hj
  omega

lemma natDegree_flatPoly_le (ε M : ℝ) (r : ℕ) :
    (flatPoly ε M r).natDegree ≤ flatD ε M r := by
  unfold flatPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_comp_le).trans ?_
  have h1 := natDegree_taylorPoly_le (flatD ε M r)
  have h2 : (Polynomial.C (-((k : ℝ) / (flatW ε M : ℝ))) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  calc (taylorPoly (flatD ε M r)).natDegree *
        (Polynomial.C (-((k : ℝ) / (flatW ε M : ℝ))) * Polynomial.X).natDegree
      ≤ flatD ε M r * 1 := Nat.mul_le_mul h1 h2
    _ = flatD ε M r := mul_one _

lemma totalDegree_aeval_le {σ : Type} (L : MvPolynomial σ ℝ) (hL : L.totalDegree ≤ 1)
    (p : Polynomial ℝ) : (Polynomial.aeval L p).totalDegree ≤ p.natDegree := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro i hi
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  have := Finset.mem_range.mp hi
  calc i * L.totalDegree ≤ i * 1 := Nat.mul_le_mul_left _ hL
    _ ≤ p.natDegree := by omega

lemma totalDegree_linear {T : ℕ} (c : Fin T → ℝ) :
    (∑ i, MvPolynomial.C (c i) * MvPolynomial.X i : MvPolynomial (Fin T) ℝ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro i _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

/-- The degree of `AKraus` is controlled by the degree parameter of `Flat`. -/
lemma totalDegree_AKraus_le (ε M : ℝ) (r T : ℕ) (x : Fin T → Bool) :
    (AKraus ε M r T x).totalDegree ≤
      Finset.univ.sup (fun k : Fin T → Fin (3 * dpp T ε + 1) =>
        flatD (ε / (2 * 2 ^ T)) ((∑ i, ((k i : ℕ) : ℝ)) * M) r) := by
  unfold AKraus
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_mono_fun
  intro k _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (totalDegree_aeval_le _ (totalDegree_linear _) _).trans ?_
  exact natDegree_flatPoly_le _ _ _

/-- The explicit bound on the degree parameter. -/
lemma flatD_bound (ε M : ℝ) (r T : ℕ) (hT : 1 ≤ T) (hM : 1 ≤ M) (hε : 0 < ε) (hε1 : ε < 1)
    (k : Fin T → Fin (3 * dpp T ε + 1)) :
    (flatD (ε / (2 * 2 ^ T)) ((∑ i, ((k i : ℕ) : ℝ)) * M) r : ℝ) ≤
      2100 * M * (T : ℝ) ^ 3 * max 1 (Real.log T) * (max 1 (Real.log (1 / ε))) ^ 2 * (r + 1) := by
  set a := max 1 (Real.log T) with ha
  set b := max 1 (Real.log (1 / ε)) with hb
  have ha1 : 1 ≤ a := le_max_left _ _
  have hb1 : 1 ≤ b := le_max_left _ _
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hTr
  have hlogε : 0 ≤ Real.log (1 / ε) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε]
    linarith
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hab1 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha1 hb1
  have haab : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb1
  have hbab : b ≤ a * b := le_mul_of_one_le_left (by linarith) ha1
  -- `d'' ≤ 8ab`
  have hdpp : (dpp T ε : ℝ) ≤ 8 * a * b := by
    unfold dpp
    have h1 := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 + 3 / 2 * (Real.log T + Real.log (1 / ε))
      by positivity)).le
    have h2 : Real.log T ≤ a := le_max_right _ _
    have h3 : Real.log (1 / ε) ≤ b := le_max_right _ _
    have e : 8 * a * b = 8 * (a * b) := by ring
    rw [e]
    linarith
  -- `J = ∑ k_i ≤ 24 T a b`
  have hJ : (∑ i, ((k i : ℕ) : ℝ)) ≤ 24 * T * a * b := by
    have hk : ∀ i, ((k i : ℕ) : ℝ) ≤ 3 * (dpp T ε : ℝ) := by
      intro i
      have := (k i).isLt
      have : (k i : ℕ) ≤ 3 * dpp T ε := by omega
      exact_mod_cast this
    calc (∑ i, ((k i : ℕ) : ℝ)) ≤ ∑ _i : Fin T, 3 * (dpp T ε : ℝ) :=
          Finset.sum_le_sum (fun i _ => hk i)
      _ = T * (3 * (dpp T ε : ℝ)) := by simp
      _ ≤ T * (3 * (8 * a * b)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 24 * T * a * b := by ring
  -- `ln(1/ε') ≤ 2.4 T b`
  have hlogε' : Real.log (1 / (ε / (2 * 2 ^ T))) =
      Real.log 2 + T * Real.log 2 + Real.log (1 / ε) := by
    rw [one_div_div, Real.log_div (by positivity) hε.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, one_div, Real.log_inv]
    ring
  have hTb : 1 ≤ (T : ℝ) * b := one_le_mul_of_one_le_of_one_le hTr hb1
  have hbTb : b ≤ (T : ℝ) * b := le_mul_of_one_le_left (by linarith) hTr
  have hL' : Real.log (1 / (ε / (2 * 2 ^ T))) ≤ 12 / 5 * T * b := by
    rw [hlogε']
    have h3 : Real.log (1 / ε) ≤ b := le_max_right _ _
    have h4 : (T : ℝ) * Real.log 2 ≤ T * 0.7 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hT07 : (T : ℝ) * 0.7 ≤ 0.7 * (T * b) := by nlinarith
    have e : 12 / 5 * (T : ℝ) * b = 12 / 5 * (T * b) := by ring
    rw [e]
    linarith
  have hL'0 : 0 ≤ Real.log (1 / (ε / (2 * 2 ^ T))) := by
    rw [hlogε']
    positivity
  have hJ0 : 0 ≤ (∑ i, ((k i : ℕ) : ℝ)) := Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
  -- the ceiling
  have hceil := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * ((9 * ((∑ i, ((k i : ℕ) : ℝ)) * M) + 1) *
      Real.log (1 / (ε / (2 * 2 ^ T))) + Real.log 2) + r by positivity)).le
  unfold flatD
  refine hceil.trans ?_
  have hTa : 1 ≤ (T : ℝ) * a := one_le_mul_of_one_le_of_one_le hTr ha1
  have hTab : 1 ≤ (T : ℝ) * a * b := one_le_mul_of_one_le_of_one_le hTa hb1
  have hX1 : 1 ≤ (T : ℝ) * a * b * M := one_le_mul_of_one_le_of_one_le hTab hM
  have h9 : 9 * ((∑ i, ((k i : ℕ) : ℝ)) * M) + 1 ≤ 217 * ((T : ℝ) * a * b * M) := by
    have h := mul_le_mul_of_nonneg_right hJ (show (0 : ℝ) ≤ M by linarith)
    have e : 24 * (T : ℝ) * a * b * M = 24 * ((T : ℝ) * a * b * M) := by ring
    rw [e] at h
    linarith
  have hprod : (9 * ((∑ i, ((k i : ℕ) : ℝ)) * M) + 1) * Real.log (1 / (ε / (2 * 2 ^ T))) ≤
      217 * ((T : ℝ) * a * b * M) * (12 / 5 * T * b) :=
    mul_le_mul h9 hL' hL'0 (by positivity)
  set X := M * (T : ℝ) ^ 3 * a * b ^ 2 with hX
  have hY : ((T : ℝ) * a * b * M) * ((T : ℝ) * b) ≤ X := by
    rw [hX]
    have hT23 : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_left hTr (show (0 : ℝ) ≤ (T : ℝ) ^ 2 by positivity)
      calc (T : ℝ) ^ 2 = (T : ℝ) ^ 2 * 1 := by ring
        _ ≤ (T : ℝ) ^ 2 * T := this
        _ = (T : ℝ) ^ 3 := by ring
    have hpos : 0 ≤ M * a * b ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hT23 hpos
    calc ((T : ℝ) * a * b * M) * ((T : ℝ) * b) = M * a * b ^ 2 * (T : ℝ) ^ 2 := by ring
      _ ≤ M * a * b ^ 2 * (T : ℝ) ^ 3 := this
      _ = M * (T : ℝ) ^ 3 * a * b ^ 2 := by ring
  have hY1 : 1 ≤ ((T : ℝ) * a * b * M) * ((T : ℝ) * b) := one_le_mul_of_one_le_of_one_le hX1 hTb
  have hX1' : 1 ≤ X := le_trans hY1 hY
  have e1 : 217 * ((T : ℝ) * a * b * M) * (12 / 5 * T * b) =
      2604 / 5 * (((T : ℝ) * a * b * M) * ((T : ℝ) * b)) := by ring
  rw [e1] at hprod
  have hprod2 : (9 * ((∑ i, ((k i : ℕ) : ℝ)) * M) + 1) * Real.log (1 / (ε / (2 * 2 ^ T))) ≤
      2604 / 5 * X := by
    have := mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ 2604 / 5 by norm_num)
    linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have e2 : 2100 * M * (T : ℝ) ^ 3 * a * b ^ 2 * ((r : ℝ) + 1) = 2100 * X * r + 2100 * X := by
    rw [hX]
    ring
  rw [e2]
  have hXr : (r : ℝ) ≤ 2100 * X * r := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2100 * X by linarith) hr0
    linarith
  linarith

end Lemma1211Proof

open Lemma1211Proof

/-- **Lemma 12.11** (arXiv:2511.09551v2, p. 66). -/
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n ℓ T : ℕ), 1 ≤ n → 1 ≤ ℓ → 1 ≤ T → ∀ (M : ℝ), 1 ≤ M →
      ∀ W : Fin T → Matrix (Fock n ℓ) (Fock n ℓ) ℂ, (∀ i, (W i).PosSemidef) →
      (∀ i j, Commute (W i) (W j)) → (∀ i, Pred127 M (W i)) →
      ∀ (r : ℕ) (ε : ℝ), 0 < ε → ε < 1 → ∀ x : Fin T → Bool,
        ∃ P : MvPolynomial (Fin T) ℝ,
          (P.totalDegree : ℝ) ≤ C * M * (T : ℝ) ^ 3 * max 1 (Real.log T) *
            (max 1 (Real.log (1 / ε))) ^ 2 * (r + 1) ∧
          opNorm ((oprod (fun i => eOp (x i) (W i)) - mvEvalOps P W) * Con (r : ℝ)) ≤ ε := by
  refine ⟨2100, by norm_num, ?_⟩
  intro n ℓ T hn hℓ hT M hM W hpsd hcomm hW r ε hε hε1 x
  refine ⟨AKraus ε M r T x, ?_, ?_⟩
  · -- degree
    have h1 := totalDegree_AKraus_le ε M r T x
    have h2 : ((Finset.univ.sup (fun k : Fin T → Fin (3 * dpp T ε + 1) =>
        flatD (ε / (2 * 2 ^ T)) ((∑ i, ((k i : ℕ) : ℝ)) * M) r) : ℕ) : ℝ) ≤
        2100 * M * (T : ℝ) ^ 3 * max 1 (Real.log T) * (max 1 (Real.log (1 / ε))) ^ 2 * (r + 1) := by
      obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin T → Fin (3 * dpp T ε + 1)))
        Finset.univ_nonempty (fun k => flatD (ε / (2 * 2 ^ T)) ((∑ i, ((k i : ℕ) : ℝ)) * M) r)
      rw [hk]
      exact flatD_bound ε M r T hT hM hε hε1 k
    calc ((AKraus ε M r T x).totalDegree : ℝ)
        ≤ ((Finset.univ.sup (fun k : Fin T → Fin (3 * dpp T ε + 1) =>
          flatD (ε / (2 * 2 ^ T)) ((∑ i, ((k i : ℕ) : ℝ)) * M) r) : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ _ := h2
  · -- norm
    have h12 := claim_12_12 n ℓ hn hℓ T hT ε hε hε1 M (by linarith) W hpsd hcomm hW x
    have h13 := claim_12_13 n ℓ hn hℓ T hT ε hε hε1 M (by linarith) W hpsd hcomm hW x r
    rw [opNorm_eq] at h12 h13 ⊢
    set A := oprod (fun i => eOp (x i) (W i)) with hA
    set B := oprod (fun i => polyOp (pPoly (dpp T ε) (x i)) (expHalf (W i))) with hB
    set Pm := mvEvalOps (AKraus ε M r T x) W with hPm
    have hCon : ‖(QMAQCMASpecForr.Con (ℓ := ℓ) (n := n) (r : ℝ))‖ ≤ 1 := by
      unfold QMAQCMASpecForr.Con
      rw [Matrix.l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro u
      split_ifs <;> simp
    have hsplit : (A - Pm) * QMAQCMASpecForr.Con (r : ℝ) =
        (A - B) * QMAQCMASpecForr.Con (r : ℝ) + (B - Pm) * QMAQCMASpecForr.Con (r : ℝ) := by
      rw [← Matrix.add_mul]
      congr 1
      abel
    rw [hsplit]
    calc ‖(A - B) * QMAQCMASpecForr.Con (r : ℝ) + (B - Pm) * QMAQCMASpecForr.Con (r : ℝ)‖
        ≤ ‖(A - B) * QMAQCMASpecForr.Con (r : ℝ)‖ + ‖(B - Pm) * QMAQCMASpecForr.Con (r : ℝ)‖ :=
          norm_add_le _ _
      _ ≤ ‖A - B‖ * ‖QMAQCMASpecForr.Con (ℓ := ℓ) (n := n) (r : ℝ)‖ + ε / 2 :=
          add_le_add (Matrix.l2_opNorm_mul _ _) h13
      _ ≤ ε / 2 * 1 + ε / 2 := by
          have := mul_le_mul h12 hCon (norm_nonneg _) (by linarith)
          linarith
      _ = ε := by ring
