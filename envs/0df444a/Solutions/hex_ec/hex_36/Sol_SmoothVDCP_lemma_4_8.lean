-- Prove2me | solution 1 for SmoothVDCP.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @agupte
-- created : 2026-12-12T07:14:06.480934+00:00
-- url     : https://prove2.me/submissions/67fdaf47-a46f-4b0e-8983-74439b932180

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

open SmoothVDCP

namespace Sol48

open Polynomial

/-- binomial polynomial `X(X-1)...(X-j+1)/j!` -/
noncomputable def P (p : ℕ) (j : ℕ) : (ZMod p)[X] :=
  C ((j.factorial : ZMod p)⁻¹) * descPochhammer (ZMod p) j

lemma factorial_ne_zero {p : ℕ} [Fact p.Prime] {j : ℕ} (hj : j < p) :
    (j.factorial : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, (Fact.out : p.Prime).dvd_factorial]
  omega

lemma binom_eq_eval {p : ℕ} [Fact p.Prime] (x : ZMod p) {j : ℕ} (hj : j < p) :
    binom x j = (P p j).eval x := by
  have hx : x = ((x.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val x).symm
  rw [P, eval_mul, eval_C, hx, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (factorial_ne_zero hj), one_mul, binom, ZMod.val_natCast,
    Nat.mod_eq_of_lt (ZMod.val_lt x)]

lemma natDegree_P {p : ℕ} [Fact p.Prime] (j : ℕ) : (P p j).natDegree ≤ j :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree (ZMod p) j).le

lemma coeff_P {p : ℕ} [Fact p.Prime] (j : ℕ) : (P p j).coeff j = (j.factorial : ZMod p)⁻¹ := by
  rw [P, coeff_C_mul]
  have := (monic_descPochhammer (ZMod p) j).coeff_natDegree
  rw [descPochhammer_natDegree] at this
  rw [this, mul_one]

lemma comp_linear_coeff {p : ℕ} (Q q : (ZMod p)[X]) (n : ℕ) (hQ : Q.natDegree ≤ n)
    (hq : q.natDegree ≤ 1) (N : ℕ) (hN : n ≤ N) :
    (Q.comp q).coeff N = if N = n then Q.coeff n * q.coeff 1 ^ n else 0 := by
  have hdeg : (Q.comp q).natDegree ≤ n :=
    natDegree_comp_le.trans ((Nat.mul_le_mul hQ hq).trans (by simp))
  split_ifs with h
  · subst h
    rw [comp_eq_sum_left, Polynomial.sum, finsetSum_coeff]
    by_cases hn : N ∈ Q.support
    · rw [Finset.sum_eq_single N]
      · rw [coeff_C_mul]
        congr 1
        have := coeff_pow_of_natDegree_le (m := N) hq
        rwa [mul_one] at this
      · intro e he hne
        have hle : e ≤ N := (le_natDegree_of_mem_supp e he).trans hQ
        rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := q ^ e), mul_zero]
        exact (natDegree_pow_le.trans (Nat.mul_le_mul_left e hq)).trans_lt (by omega)
      · intro h; exact absurd hn h
    · rw [notMem_support_iff.mp hn, zero_mul]
      refine Finset.sum_eq_zero fun e he => ?_
      have hle : e ≤ N := (le_natDegree_of_mem_supp e he).trans hQ
      have hne : e ≠ N := fun h => hn (h ▸ he)
      rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := q ^ e), mul_zero]
      exact (natDegree_pow_le.trans (Nat.mul_le_mul_left e hq)).trans_lt (by omega)
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma lin_natDegree {p : ℕ} (z u : ZMod p) : (C z + X * C u).natDegree ≤ 1 := by
  rw [add_comm, X_mul_C]; exact natDegree_linear_le

lemma lin_coeff {p : ℕ} (z u : ZMod p) : (C z + X * C u).coeff 1 = u := by
  simp [coeff_C]

lemma lin_eval {p : ℕ} (z u t : ZMod p) : (C z + X * C u).eval t = z + t * u := by
  simp only [eval_add, eval_C, eval_mul, eval_X]


open scoped fwdDiff in
lemma binomCoeff_eq_fwdDiff {p : ℕ} (g : ZMod p → ZMod p) (m : ℕ) :
    binomCoeff g m = (fwdDiff (1 : ZMod p))^[m] g 0 := by
  rw [fwdDiff_iter_eq_sum_shift, binomCoeff]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [zsmul_eq_mul, smul_eq_mul]

open scoped fwdDiff in
lemma newton {p : ℕ} [Fact p.Prime] (Q : (ZMod p)[X]) (D : ℕ) (hQ : Q.natDegree < D)
    (t : ZMod p) :
    Q.eval t = ∑ k ∈ Finset.range D, binom t k * binomCoeff Q.eval k := by
  have h1 := shift_eq_sum_fwdDiff_iter (1 : ZMod p) Q.eval t.val 0
  rw [zero_add, nsmul_one, ZMod.natCast_zmod_val] at h1
  rw [h1]
  simp only [binom, binomCoeff_eq_fwdDiff, nsmul_eq_mul]
  have hz : ∀ k, D ≤ k → (fwdDiff (1 : ZMod p))^[k] Q.eval 0 = 0 := fun k hk => by
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)]; rfl
  rw [Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_right (t.val+1) D)),
    Finset.sum_subset (Finset.range_subset_range.2 (Nat.le_add_left D (t.val+1)))]
  · intro k hk hk'; simp at hk hk'; rw [hz k hk', mul_zero]
  · intro k hk hk'; simp at hk hk'
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]

lemma sum_range_split {M : Type*} [AddCommMonoid M] (F : ℕ → M) (d : ℕ) (hd : 1 ≤ d) :
    ∑ k ∈ Finset.range d, F k = F 0 + ∑ k ∈ Finset.Icc 1 (d - 1), F k := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), Nat.add_sub_cancel]
  rfl

theorem main (p : ℕ) [Fact p.Prime] (L : Type*) [AddCommGroup L] (r : ℕ)
    (π : L →+ (Fin r → ZMod p)) (_hπ : Function.Surjective π)
    (ℓ d : ℕ) (hd1 : 1 ≤ d) (hdp : d < p)
    (f : Fin ℓ → ZMod p → L) (a : Fin ℓ → ℕ → (Fin r → ZMod p))
    (hf : ∀ i x, π (f i x) = ∑ j ∈ Finset.Icc 1 d, binom x j • a i j)
    (u z : Fin ℓ → ZMod p) (_hu : u ≠ 0) (h6 : ∑ i, (u i) ^ d • a i d = 0) :
    ∃ b : ℕ → (Fin r → ZMod p), ∀ t : ZMod p,
      π (∑ i, (f i (z i + t * u i) - f i (z i))) = ∑ j ∈ Finset.Icc 1 (d - 1), binom t j • b j := by
  set g : ZMod p → (Fin r → ZMod p) := fun t => π (∑ i, (f i (z i + t * u i) - f i (z i))) with hg
  refine ⟨fun k => binomCoeff g k, fun t => ?_⟩
  have hdp' : ∀ j ∈ Finset.Icc 1 d, j < p := fun j hj => by simp at hj; omega
  let Q : Fin r → (ZMod p)[X] := fun m => ∑ i, ∑ j ∈ Finset.Icc 1 d,
      ((P p j).comp (C (z i) + X * C (u i)) - C ((P p j).eval (z i))) * C (a i j m)
  have hQeval : ∀ m s, (Q m).eval s = g s m := by
    intro m s
    simp only [Q, hg, map_sum, map_sub, hf, eval_finsetSum, Finset.sum_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, eval_mul, eval_sub, eval_comp, eval_C, lin_eval]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [binom_eq_eval _ (hdp' j hj), binom_eq_eval _ (hdp' j hj), sub_mul]
  have hQdeg : ∀ m, (Q m).natDegree < d := by
    intro m
    have : (Q m).natDegree ≤ d - 1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      simp only [Q, finsetSum_coeff, coeff_mul_C, coeff_sub, coeff_C,
        if_neg (show N ≠ 0 by omega), sub_zero]
      have key : ∀ i, ∑ j ∈ Finset.Icc 1 d,
          ((P p j).comp (C (z i) + X * C (u i))).coeff N * a i j m =
          if N = d then (d.factorial : ZMod p)⁻¹ * (u i ^ d * a i d m) else 0 := by
        intro i
        rw [Finset.sum_eq_single d]
        · rw [comp_linear_coeff _ _ d (natDegree_P d) (lin_natDegree _ _) N (by omega),
            lin_coeff, coeff_P]
          split_ifs <;> ring
        · intro j hj hjd
          simp at hj
          rw [comp_linear_coeff _ _ j (natDegree_P j) (lin_natDegree _ _) N (by omega),
            if_neg (by omega), zero_mul]
        · intro h; simp at h; omega
      simp only [key]
      split_ifs with hNd
      · rw [← Finset.mul_sum]
        have := congrFun h6 m
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        rw [this, mul_zero]
      · simp
    omega
  ext m
  show g t m = _
  rw [← hQeval, newton (Q m) d (hQdeg m) t, sum_range_split _ d hd1]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hfun : (Q m).eval = fun s => g s m := funext (hQeval m)
  have hcoord : ∀ k, binomCoeff (fun s => g s m) k = binomCoeff g k m := by
    intro k; simp [binomCoeff, Finset.sum_apply]
  rw [hfun]
  simp only [hcoord]
  have h0 : binomCoeff g 0 m = 0 := by simp [binomCoeff, hg]
  rw [h0, mul_zero, zero_add]

end Sol48

theorem solution (p : ℕ) [Fact p.Prime] (L : Type*) [AddCommGroup L] (r : ℕ)
    (π : L →+ (Fin r → ZMod p)) (hπ : Function.Surjective π)
    (ℓ d : ℕ) (hd1 : 1 ≤ d) (hdp : d < p)
    (f : Fin ℓ → ZMod p → L) (a : Fin ℓ → ℕ → (Fin r → ZMod p))
    (hf : ∀ i x, π (f i x) = ∑ j ∈ Finset.Icc 1 d, binom x j • a i j)
    (u z : Fin ℓ → ZMod p) (hu : u ≠ 0) (h6 : ∑ i, (u i) ^ d • a i d = 0) :
    ∃ b : ℕ → (Fin r → ZMod p), ∀ t : ZMod p,
      π (∑ i, (f i (z i + t * u i) - f i (z i))) = ∑ j ∈ Finset.Icc 1 (d - 1), binom t j • b j :=
  Sol48.main p L r π hπ ℓ d hd1 hdp f a hf u z hu h6
