-- Prove2me | solution 1 for RSCapacity.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:31:42.912418+00:00
-- url     : https://prove2.me/submissions/5ab8185e-42f6-4b02-af36-1f445a4dbc20

import Mathlib
import Definitions.hex_59.hex_60.Def_RSCapacity_DiffSubst
import Definitions.hex_d3.hex_04.Def_RSCapacity_InterpSpace

open Polynomial

set_option autoImplicit false

namespace RSCapacity

open MvPolynomial

private theorem degreeOf_interpMonomial_succ_le
    {F : Type*} [Field F] {r : ℕ} (a b₀ b₁ : ℕ)
    (v : Fin (r - 1) → ℕ) (j : Fin (r + 1)) :
    (interpMonomial (F := F) (r := r) a b₀ b₁ v).degreeOf j.succ ≤
      b₀ + b₁ + absV (r := r) v := by
  classical
  have hpow (k : Fin (r + 2)) (n : ℕ) :
      ((MvPolynomial.X k : MvPolynomial (Fin (r + 2)) F) ^ n).degreeOf j.succ ≤ n := by
    by_cases h : j.succ = k
    · subst k
      exact (degreeOf_X_self_pow (R := F) j.succ n).le
    · exact (degreeOf_X_pow_of_ne (R := F) n h).le.trans (Nat.zero_le n)

  unfold interpMonomial absV
  refine (degreeOf_mul_le j.succ _ _).trans (add_le_add ?_ ?_)
  · refine (degreeOf_mul_le j.succ _ _).trans (add_le_add ?_ (hpow 2 b₁))
    refine (degreeOf_mul_le j.succ _ _).trans ?_
    simpa only [degreeOf_X_pow_of_ne a (Fin.succ_ne_zero j), Nat.zero_add]
      using hpow 1 b₀
  · refine (degreeOf_prod_le j.succ Finset.univ _).trans ?_
    exact Finset.sum_le_sum fun i _ => hpow (tailIdx r i) (v i)

end RSCapacity

namespace RSCapacity

open MvPolynomial
open scoped BigOperators

private theorem weightedTotalDegree'_interpMonomial_le
    {F : Type*} [Field F] {K r : ℕ} (hr : 1 ≤ r) (hrK : r < K)
    (a b₀ b₁ : ℕ) (v : Fin (r - 1) → ℕ) :
    weightedTotalDegree' (diffWeight K r)
        (interpMonomial (F := F) (r := r) a b₀ b₁ v) ≤
      ((a + (K - 1) * (b₀ + b₁ + absV (r := r) v) : ℕ) : WithBot ℕ) := by
  classical
  let w := diffWeight K r
  have h0 : w 0 = 1 := by simp [w, diffWeight]
  have hw (i : Fin (r + 2)) : w i ≤ K - 1 := by
    refine Fin.cases (motive := fun j => w j ≤ K - 1) ?_ ?_ i
    · rw [h0]
      omega
    · intro j
      change K - 1 - (j : ℕ) ≤ K - 1
      exact Nat.sub_le _ _

  have hp (i : Fin (r + 2)) (n : ℕ) :
      IsWeightedHomogeneous w ((MvPolynomial.X i : MvPolynomial (Fin (r + 2)) F) ^ n)
        (w i * n) := by
    simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm] using
      (isWeightedHomogeneous_X F w i).pow n

  let t (i : Fin (r - 1)) := w (tailIdx r i) * v i
  have ht : IsWeightedHomogeneous w
      (∏ i, (MvPolynomial.X (tailIdx r i) : MvPolynomial (Fin (r + 2)) F) ^ v i)
      (∑ i, t i) :=
    IsWeightedHomogeneous.prod Finset.univ _ t
      (fun i _ => hp (tailIdx r i) (v i))

  have hmon : IsWeightedHomogeneous w
      (interpMonomial (F := F) (r := r) a b₀ b₁ v)
      (w 0 * a + w 1 * b₀ + w 2 * b₁ + ∑ i, t i) :=
    (((hp 0 a).mul (hp 1 b₀)).mul (hp 2 b₁)).mul ht

  have htail : (∑ i, t i) ≤ (K - 1) * absV (r := r) v := by
    rw [absV, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul_right (v i) (hw (tailIdx r i))

  have hn : w 0 * a + w 1 * b₀ + w 2 * b₁ + ∑ i, t i ≤
      a + (K - 1) * (b₀ + b₁ + absV (r := r) v) := by
    have h₀ := Nat.mul_le_mul_right b₀ (hw 1)
    have h₁ := Nat.mul_le_mul_right b₁ (hw 2)
    simpa only [h0, one_mul, Nat.mul_add, ← Nat.add_assoc] using
      (add_le_add (add_le_add (Nat.add_le_add_left h₀ a) h₁) htail)
  change weightedTotalDegree' w _ ≤ _
  apply Finset.sup_le
  intro d hd
  exact WithBot.coe_le_coe.mpr ((hmon (MvPolynomial.mem_support_iff.mp hd)).le.trans hn)

end RSCapacity

open Polynomial
open scoped BigOperators

namespace RSCapacity

private theorem degree_diffEval_interpMonomial_le
    {F : Type*} [Field F] {K r : ℕ} (hK : 2 ≤ K)
    (P : F[X]) (hP : P.degree < (K : WithBot ℕ))
    (a b₀ b₁ : ℕ) (v : Fin (r - 1) → ℕ) :
    (diffEval (interpMonomial (F := F) (r := r) a b₀ b₁ v) P).degree ≤
      ↑(a + (K - 1) * (b₀ + b₁ + absV (r := r) v)) := by
  classical
  have hP' : P.natDegree ≤ K - 1 := by
    by_cases hz : P = 0
    · subst P
      simp
    · have hlt : P.natDegree < K := (natDegree_lt_iff_degree_lt hz).2 hP
      omega

  let E : Fin (r + 2) → F[X] :=
    Fin.cases (motive := fun _ => F[X]) X
      (fun j : Fin (r + 1) => hasseDeriv (j : ℕ) P)

  have hE (i : Fin (r + 2)) : (E i).natDegree ≤ K - 1 := by
    refine Fin.cases (motive := fun t => (E t).natDegree ≤ K - 1) ?_ ?_ i
    · simpa only [E, Fin.cases_zero, natDegree_X] using
        (show 1 ≤ K - 1 by omega)
    · intro j
      have hj := natDegree_hasseDeriv_le P (j : ℕ)
      simp only [E, Fin.cases_succ]
      exact hj.trans ((Nat.sub_le _ _).trans hP')

  have hpow (i : Fin (r + 2)) (n : ℕ) :
      (E i ^ n).natDegree ≤ n * (K - 1) :=
    natDegree_pow_le_of_le n (hE i)

  have hX : (E 0 ^ a).natDegree ≤ a := by
    simpa only [E, Fin.cases_zero] using (natDegree_X_pow_le (R := F) a)

  have htail :
      (∏ i, E (tailIdx r i) ^ v i).natDegree ≤ absV (r := r) v * (K - 1) := by
    calc
      _ ≤ ∑ i, (E (tailIdx r i) ^ v i).natDegree :=
        natDegree_prod_le Finset.univ (fun i => E (tailIdx r i) ^ v i)
      _ ≤ ∑ i, v i * (K - 1) :=
        Finset.sum_le_sum (fun i _ => hpow (tailIdx r i) (v i))
      _ = absV (r := r) v * (K - 1) :=
        (Finset.sum_mul Finset.univ v (K - 1)).symm

  change (MvPolynomial.aeval E
    (interpMonomial (F := F) (r := r) a b₀ b₁ v)).degree ≤ _
  apply natDegree_le_iff_degree_le.mp
  simp only [interpMonomial, map_mul, map_prod, map_pow, MvPolynomial.aeval_X]
  calc
    _ ≤ a + b₀ * (K - 1) + b₁ * (K - 1) + absV (r := r) v * (K - 1) :=
      natDegree_mul_le_of_le
        (natDegree_mul_le_of_le
          (natDegree_mul_le_of_le hX (hpow 1 b₀)) (hpow 2 b₁)) htail
    _ = a + (K - 1) * (b₀ + b₁ + absV (r := r) v) := by ring

end RSCapacity

open RSCapacity

theorem solution {F : Type*} [Field F] (A K r m : ℕ) (c s : ℝ) (hr : 1 ≤ r) (hrK : r < K)
    (hKA : K ≤ A) (hc : 1 < c) (hcs : c < s) (hsu : s < (A : ℝ) / ((K : ℝ) - 1))
    (Q : MvPolynomial (Fin (r + 2)) F) (hQ : Q ∈ interpSpace F A K r m c s) :
    (∀ j : Fin (r + 1), Q.degreeOf j.succ ≤ Bdeg m A K) ∧
    Q.weightedTotalDegree' (diffWeight K r) < ((m * A : ℕ) : WithBot ℕ) ∧
    ∀ P : F[X], P.degree < K → (diffEval Q P).degree < ((m * A : ℕ) : WithBot ℕ) := by
  classical
  unfold interpSpace at hQ
  induction hQ using Submodule.span_induction with
  | mem q h =>
    obtain ⟨a, b₀, b₁, v, _, _, hB, hA, rfl⟩ := h
    have hA' : ((a + (K - 1) * (b₀ + b₁ + absV (r := r) v) : ℕ) : WithBot ℕ) <
        ((m * A : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hA
    exact ⟨fun j => (degreeOf_interpMonomial_succ_le (F := F) (r := r) a b₀ b₁ v j).trans hB,
      (weightedTotalDegree'_interpMonomial_le (F := F) hr hrK a b₀ b₁ v).trans_lt hA',
      fun P hP => (degree_diffEval_interpMonomial_le (r := r) (K := K) (by omega) P hP a b₀ b₁ v).trans_lt hA'⟩
  | zero =>
    have hbot : (⊥ : WithBot ℕ) < ((m * A : ℕ) : WithBot ℕ) := WithBot.bot_lt_coe _
    refine ⟨fun j => by simp, ?_, fun P _ => ?_⟩
    · simpa only [MvPolynomial.weightedTotalDegree'_zero] using hbot
    · simpa only [diffEval, map_zero, Polynomial.degree_zero] using hbot
  | add p q _ _ hp hq =>
    refine ⟨fun j => (MvPolynomial.degreeOf_add_le j.succ p q).trans (max_le (hp.1 j) (hq.1 j)), ?_, ?_⟩
    · unfold MvPolynomial.weightedTotalDegree' at *
      apply lt_of_le_of_lt (Finset.sup_mono MvPolynomial.support_add)
      rw [Finset.sup_union]
      exact max_lt hp.2.1 hq.2.1
    · intro P hP
      simp only [diffEval, map_add]
      exact (Polynomial.degree_add_le _ _).trans_lt (max_lt (hp.2.2 P hP) (hq.2.2 P hP))
  | smul b q _ hq =>
    refine ⟨fun j => ?_, ?_, ?_⟩
    · rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.degreeOf_C_mul_le q j.succ b).trans (hq.1 j)
    · exact lt_of_le_of_lt (Finset.sup_mono MvPolynomial.support_smul) hq.2.1
    · intro P hP
      simp only [diffEval, map_smul]
      exact (Polynomial.degree_smul_le b _).trans_lt (hq.2.2 P hP)
