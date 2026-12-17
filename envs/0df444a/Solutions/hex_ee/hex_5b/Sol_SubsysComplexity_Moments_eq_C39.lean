-- Prove2me | solution 1 for SubsysComplexity.Moments.eq_C39
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:42:52.598312+00:00
-- url     : https://prove2.me/submissions/394683ef-ad57-4b2b-9a43-eb95b8e0c2db
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_74.hex_9d.Def_SubsysComplexity_Moments_States
import Theorems.hex_6e.hex_e6.Thm_SubsysComplexity_Moments_eq_C38

noncomputable section

open SubsysComplexity.Moments
open Matrix MeasureTheory QAdvFew.PoQOracle.Supplement
open scoped Matrix ComplexOrder

namespace A8C39

lemma trace_pow_eq {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (m : ℕ) : (A ^ m).trace = ∑ i, ((hA.eigenvalues i : ℂ)) ^ m := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp

/-- For a density matrix `σ` and `m ≥ 1`, `0 ≤ tr σ^m ≤ 1`. -/
lemma trace_pow_bounds {ι : Type} [Fintype ι] [DecidableEq ι] (σ : Matrix ι ι ℂ)
    (hσ : IsDensity σ) (m : ℕ) (hm : 1 ≤ m) :
    0 ≤ (σ ^ m).trace.re ∧ (σ ^ m).trace.re ≤ 1 := by
  have hH : σ.IsHermitian := hσ.1.1
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hσ.1.eigenvalues_nonneg
  have hsum : ∑ i, hH.eigenvalues i = 1 := by
    have := hH.trace_eq_sum_eigenvalues
    rw [hσ.2] at this
    have h := congrArg Complex.re this
    rw [Complex.re_sum] at h
    simp only [Complex.one_re, Complex.ofReal_re] at h
    exact h.symm
  have hle1 : ∀ i, hH.eigenvalues i ≤ 1 := fun i => by
    have := Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    linarith
  have htr : (σ ^ m).trace.re = ∑ i, hH.eigenvalues i ^ m := by
    rw [trace_pow_eq σ hH m, Complex.re_sum]
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr]
  constructor
  · exact Finset.sum_nonneg (fun i _ => pow_nonneg (hnn i) m)
  · calc ∑ i, hH.eigenvalues i ^ m ≤ ∑ i, hH.eigenvalues i :=
          Finset.sum_le_sum (fun i _ => pow_le_of_le_one (hnn i) (hle1 i) (by omega))
      _ = 1 := hsum

lemma mprod_bounds (s : Multiset ℝ) (h0 : ∀ x ∈ s, 0 ≤ x) (h1 : ∀ x ∈ s, x ≤ 1) :
    0 ≤ s.prod ∧ s.prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha0 := h0 a (Multiset.mem_cons_self a s)
    have ha1 := h1 a (Multiset.mem_cons_self a s)
    obtain ⟨hs0, hs1⟩ := ih (fun x hx => h0 x (Multiset.mem_cons_of_mem hx))
      (fun x hx => h1 x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.prod_cons]
    exact ⟨mul_nonneg ha0 hs0, mul_le_one₀ ha1 hs0 hs1⟩

lemma prod_trace_bounds {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (π : Equiv.Perm (Fin k))
    (σ : Matrix ι ι ℂ) (hσ : IsDensity σ) :
    0 ≤ ((cycleParts π).map (fun m => (σ ^ m).trace.re)).prod ∧
      ((cycleParts π).map (fun m => (σ ^ m).trace.re)).prod ≤ 1 := by
  apply mprod_bounds
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hx
    exact (trace_pow_bounds σ hσ m (Nat.Partition.parts_pos _ hm)).1
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hx
    exact (trace_pow_bounds σ hσ m (Nat.Partition.parts_pos _ hm)).2

lemma numCycles_le {k : ℕ} (π : Equiv.Perm (Fin k)) : numCycles π ≤ k := by
  unfold numCycles cycleParts
  have hsum := π.partition.parts_sum
  have h := Multiset.card_nsmul_le_sum (s := π.partition.parts) (a := 1)
    (fun x hx => Nat.Partition.parts_pos _ hx)
  simp only [smul_eq_mul, mul_one, Fintype.card_fin] at h hsum
  omega

end A8C39

open A8C39 in
/-- **Eq. (C.39)** (arXiv:2510.18832v2, p. 44): Haar moment bound. With `U`, `ψ`, `ρ`, `σ` as in
Eq. (C.38) and `D = D_A D_B`,
`E_{µ_H}[(tr ρσ)^k] ≤ Σ_{π∈S_k} D_B^{ℓ(π)} / (D(D+1)⋯(D+k−1)) ≤ k! D_B^k / D^k = k!/D_A^k`. -/
theorem solution {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (k : ℕ) (ψ : EuclideanSpace ℂ (ιA × ιB)) (hψ : ‖ψ‖ = 1)
    (σ : Matrix ιA ιA ℂ) (hσ : IsDensity σ) :
    let D : ℝ := (Fintype.card ιA * Fintype.card ιB : ℕ)
    let DA : ℝ := Fintype.card ιA
    let DB : ℝ := Fintype.card ιB
    let E := ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k
      ∂(haarU (ιA × ιB))
    let S := (∑ π : Equiv.Perm (Fin k), DB ^ numCycles π) / ∏ i ∈ Finset.range k, (D + i)
    E ≤ S ∧ S ≤ (k.factorial : ℝ) * DB ^ k / D ^ k ∧
      (k.factorial : ℝ) * DB ^ k / D ^ k = (k.factorial : ℝ) / DA ^ k := by
  intro D DA DB E S
  -- both factors are nonempty, since `ψ` is a unit vector
  have hne : Nonempty (ιA × ιB) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : ψ = 0 := by
      ext p
      exact (IsEmpty.false p).elim
    rw [this, norm_zero] at hψ
    norm_num at hψ
  obtain ⟨⟨a, b⟩⟩ := hne
  have hA1 : (1 : ℝ) ≤ DA := by
    show (1 : ℝ) ≤ (Fintype.card ιA : ℝ)
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨a⟩
  have hB1 : (1 : ℝ) ≤ DB := by
    show (1 : ℝ) ≤ (Fintype.card ιB : ℝ)
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨b⟩
  have hD : D = DA * DB := by
    show ((Fintype.card ιA * Fintype.card ιB : ℕ) : ℝ) = (Fintype.card ιA : ℝ) * Fintype.card ιB
    push_cast
    ring
  have hD1 : (1 : ℝ) ≤ D := by
    rw [hD]
    nlinarith
  have hD0 : (0 : ℝ) < D := by linarith
  -- the denominator of (C.38) is `D(D+1)⋯(D+k−1)`
  have hden : ∏ i ∈ Finset.Icc 1 k, ((Fintype.card ιA * Fintype.card ιB : ℕ) + k - i : ℝ) =
      ∏ i ∈ Finset.range k, (D + i) := by
    apply Finset.prod_nbij' (fun i => k - i) (fun i => k - i)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range, Finset.coe_Icc,
        Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at hi ⊢
      omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range, Finset.coe_Icc,
        Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at hi ⊢
      omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range, Finset.coe_Icc,
        Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at hi
      omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_Icc, Finset.mem_range, Finset.coe_Icc,
        Finset.coe_range, Set.mem_Icc, Set.mem_Iio] at hi
      omega
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi
      rw [Nat.cast_sub hi.2]
      ring
  have hdenpos : 0 < ∏ i ∈ Finset.range k, (D + i) :=
    Finset.prod_pos (fun i _ => by positivity)
  have hdenge : D ^ k ≤ ∏ i ∈ Finset.range k, (D + i) := by
    calc D ^ k = ∏ _i ∈ Finset.range k, D := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, (D + i) :=
        Finset.prod_le_prod (fun i _ => hD0.le) (fun i _ => by
          have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
          linarith)
  refine ⟨?_, ?_, ?_⟩
  · -- `E ≤ S`, from (C.38) and `0 ≤ ∏ tr σ^{λ_i} ≤ 1`
    show ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k
      ∂(haarU (ιA × ιB)) ≤ S
    rw [eq_C38 k ψ hψ σ hσ, hden]
    apply div_le_div_of_nonneg_right _ hdenpos.le
    apply Finset.sum_le_sum
    intro π _
    have hb := prod_trace_bounds π σ hσ
    have hp : (0 : ℝ) ≤ (Fintype.card ιB : ℝ) ^ numCycles π := by positivity
    exact mul_le_of_le_one_right hp hb.2
  · -- `S ≤ k! D_B^k / D^k`
    apply div_le_div₀ (by positivity) _ (by positivity) hdenge
    calc ∑ π : Equiv.Perm (Fin k), DB ^ numCycles π ≤ ∑ _π : Equiv.Perm (Fin k), DB ^ k :=
          Finset.sum_le_sum (fun π _ => pow_le_pow_right₀ hB1 (numCycles_le π))
      _ = (k.factorial : ℝ) * DB ^ k := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
  · -- `k! D_B^k / D^k = k! / D_A^k`
    rw [hD, mul_pow]
    have hA0 : DA ≠ 0 := by linarith
    have hB0 : DB ≠ 0 := by linarith
    field_simp
