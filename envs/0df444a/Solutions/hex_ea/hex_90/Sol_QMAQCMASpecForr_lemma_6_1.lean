-- Prove2me | solution 1 for QMAQCMASpecForr.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:03:07.540622+00:00
-- url     : https://prove2.me/submissions/e1c18a43-8d3d-4a72-ad62-c52f7cb4f2f6

import Mathlib
import Definitions.hex_61.hex_ef.Def_QMAQCMASpecForr_QueryModel

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace Lemma61Proof

section Euclid

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A vector as an element of the Euclidean space `ℓ²(ι)`. -/
noncomputable def E (ψ : ι → ℂ) : EuclideanSpace ℂ ι := WithLp.toLp 2 ψ

lemma E_sub (ψ φ : ι → ℂ) : E (ψ - φ) = E ψ - E φ := rfl

lemma E_add (ψ φ : ι → ℂ) : E (ψ + φ) = E ψ + E φ := rfl

lemma E_zero : E (0 : ι → ℂ) = 0 := rfl

lemma norm_E_sq (ψ : ι → ℂ) : ‖E ψ‖ ^ 2 = ∑ r, ‖ψ r‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma sum_normsq_eq_re (z : ι → ℂ) : ∑ r, ‖z r‖ ^ 2 = (star z ⬝ᵥ z).re := by
  simp only [dotProduct, Pi.star_apply]
  rw [Complex.re_sum]
  congr 1
  funext r
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

lemma eq_of_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

/-- Unitary matrices preserve the Euclidean norm. -/
lemma norm_unitary (V : Matrix ι ι ℂ) (hV : V ∈ Matrix.unitaryGroup ι ℂ) (ψ : ι → ℂ) :
    ‖E (V *ᵥ ψ)‖ = ‖E ψ‖ := by
  apply eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
  rw [norm_E_sq, norm_E_sq, sum_normsq_eq_re, sum_normsq_eq_re, Matrix.star_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hu : Vᴴ * V = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hV
    rwa [Matrix.star_eq_conjTranspose] at this
  rw [hu, Matrix.one_mulVec]

end Euclid

variable {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- Phase oracles preserve the Euclidean norm. -/
lemma norm_phase (f : Cube n → Bool) (ψ : Reg n W → ℂ) :
    ‖E (phaseOracle (W := W) f *ᵥ ψ)‖ = ‖E ψ‖ := by
  apply eq_of_sq_eq (norm_nonneg _) (norm_nonneg _)
  rw [norm_E_sq, norm_E_sq]
  congr 1
  funext r
  simp only [phaseOracle, Matrix.mulVec_diagonal]
  split_ifs <;> simp

/-- Every intermediate state has the norm of the initial vector. -/
lemma norm_stateBefore (A : QAlg n W) (fS fU : Cube n → Bool) (ψ₀ : Reg n W → ℂ) (k : ℕ) :
    ‖E (stateBefore A fS fU ψ₀ k)‖ = ‖E ψ₀‖ := by
  induction k with
  | zero =>
    rw [stateBefore]
    exact norm_unitary _ (A.unitary 0) ψ₀
  | succ k ih =>
    rw [stateBefore]
    by_cases h : k < A.T
    · rw [dif_pos h, norm_unitary _ (A.unitary _), norm_phase, ih]
    · rw [dif_neg h]
      exact ih

/-- The error introduced at gate `k` when the `S`-oracle is replaced by the `Δ`-oracle. -/
noncomputable def defect (A : QAlg n W) (fS fΔ fU : Cube n → Bool) (ψ₀ : Reg n W → ℂ)
    (k : ℕ) : ℝ :=
  if h : k < A.T then
    (if A.toU ⟨k, h⟩ then 0 else
      ‖E ((phaseOracle (W := W) fS - phaseOracle fΔ) *ᵥ stateBefore A fΔ fU ψ₀ k)‖)
  else 0

/-- The hybrid argument: the two runs differ by at most the sum of the per-gate defects. -/
lemma hybrid (A : QAlg n W) (fS fΔ fU : Cube n → Bool) (ψ₀ : Reg n W → ℂ) (j : ℕ) :
    ‖E (stateBefore A fS fU ψ₀ j - stateBefore A fΔ fU ψ₀ j)‖ ≤
      ∑ k ∈ Finset.range j, defect A fS fΔ fU ψ₀ k := by
  induction j with
  | zero => simp [stateBefore, E_zero]
  | succ j ih =>
    rw [Finset.sum_range_succ, stateBefore, stateBefore]
    by_cases h : j < A.T
    · rw [dif_pos h, dif_pos h, ← Matrix.mulVec_sub, norm_unitary _ (A.unitary _)]
      have key : ∀ (O1 O2 : Matrix (Reg n W) (Reg n W) ℂ) (a b : Reg n W → ℂ),
          O1 *ᵥ a - O2 *ᵥ b = O1 *ᵥ (a - b) + (O1 - O2) *ᵥ b := by
        intro O1 O2 a b
        rw [Matrix.mulVec_sub, Matrix.sub_mulVec]
        abel
      rw [key, E_add]
      refine (norm_add_le _ _).trans ?_
      rw [norm_phase]
      have hdj : defect A fS fΔ fU ψ₀ j = if A.toU ⟨j, h⟩ then 0 else
          ‖E ((phaseOracle (W := W) fS - phaseOracle fΔ) *ᵥ stateBefore A fΔ fU ψ₀ j)‖ := by
        unfold defect
        rw [dif_pos h]
      rw [hdj]
      by_cases hU : A.toU ⟨j, h⟩ = true
      · simp only [hU, if_true, sub_self, Matrix.zero_mulVec, E_zero, norm_zero, add_zero]
        exact ih
      · simp only [hU, if_false, Bool.false_eq_true]
        linarith
    · rw [dif_neg h, dif_neg h]
      have hdj : defect A fS fΔ fU ψ₀ j = 0 := by
        unfold defect
        rw [dif_neg h]
      rw [hdj, add_zero]
      exact ih

/-- The defect of an `S`-gate is controlled by the mass on `S ∖ Δ`. -/
lemma defect_sq_le (S Δ : Finset (Cube n)) (hΔ : Δ ⊆ S) (ψ : Reg n W → ℂ) :
    ‖E ((phaseOracle (W := W) (memF S) - phaseOracle (memF Δ)) *ᵥ ψ)‖ ^ 2 ≤
      4 * ∑ x ∈ S \ Δ, ∑ b : Bool, ∑ z : W, ‖ψ (b, x, z)‖ ^ 2 := by
  rw [norm_E_sq]
  have hpt : ∀ r : Reg n W,
      ‖((phaseOracle (W := W) (memF S) - phaseOracle (memF Δ)) *ᵥ ψ) r‖ ^ 2 ≤
        4 * (if r.2.1 ∈ S \ Δ then ‖ψ r‖ ^ 2 else 0) := by
    intro r
    rw [Matrix.sub_mulVec, Pi.sub_apply]
    simp only [phaseOracle, Matrix.mulVec_diagonal]
    rw [← sub_mul, norm_mul, mul_pow]
    obtain ⟨b, x, z⟩ := r
    dsimp only
    have hψ := sq_nonneg ‖ψ (b, x, z)‖
    by_cases hS : x ∈ S <;> by_cases hD : x ∈ Δ
    · have e1 : memF S x = true := by simp [memF, hS]
      have e2 : memF Δ x = true := by simp [memF, hD]
      simp only [e1, e2]
      cases b <;> simp <;> split_ifs <;> positivity
    · have e1 : memF S x = true := by simp [memF, hS]
      have e2 : memF Δ x = false := by simp [memF, hD]
      have hx : x ∈ S \ Δ := Finset.mem_sdiff.mpr ⟨hS, hD⟩
      simp only [e1, e2, hx, if_true]
      cases b
      · simp
      · norm_num
    · exact absurd (hΔ hD) hS
    · have e1 : memF S x = false := by simp [memF, hS]
      have e2 : memF Δ x = false := by simp [memF, hD]
      simp only [e1, e2]
      cases b <;> simp <;> split_ifs <;> positivity
  calc ∑ r, ‖((phaseOracle (W := W) (memF S) - phaseOracle (memF Δ)) *ᵥ ψ) r‖ ^ 2
      ≤ ∑ r : Reg n W, 4 * (if r.2.1 ∈ S \ Δ then ‖ψ r‖ ^ 2 else 0) :=
        Finset.sum_le_sum fun r _ => hpt r
    _ = 4 * ∑ x ∈ S \ Δ, ∑ b : Bool, ∑ z : W, ‖ψ (b, x, z)‖ ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ S \ Δ)]
        have h0 : ∑ x ∈ Finset.univ.filter (fun x => x ∉ S \ Δ),
            ∑ b : Bool, ∑ z : W, (if x ∈ S \ Δ then ‖ψ (b, x, z)‖ ^ 2 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp [hx]
        rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
        apply Finset.sum_congr rfl
        intro x hx
        simp [hx]

/-- The `b = 1` part of a vector. -/
noncomputable def tPart (χ : Reg n W → ℂ) : Reg n W → ℂ := fun r => if r.1 then χ r else 0

/-- The `b = 0` part of a vector. -/
noncomputable def fPart (χ : Reg n W → ℂ) : Reg n W → ℂ := fun r => if r.1 then 0 else χ r

lemma norm_tPart_sq (χ : Reg n W → ℂ) :
    ‖E (tPart χ)‖ ^ 2 = ∑ r : Reg n W, if r.1 then ‖χ r‖ ^ 2 else 0 := by
  rw [norm_E_sq]
  congr 1
  funext r
  unfold tPart
  split_ifs <;> simp

lemma norm_sq_split (χ : Reg n W → ℂ) :
    ‖E χ‖ ^ 2 = ‖E (tPart χ)‖ ^ 2 + ‖E (fPart χ)‖ ^ 2 := by
  rw [norm_E_sq, norm_E_sq, norm_E_sq, ← Finset.sum_add_distrib]
  congr 1
  funext r
  unfold tPart fPart
  split_ifs <;> simp

lemma norm_diff_split (ψ φ : Reg n W → ℂ) :
    ‖E (ψ - φ)‖ ^ 2 = ‖E (tPart ψ - tPart φ)‖ ^ 2 + ‖E (fPart ψ - fPart φ)‖ ^ 2 := by
  rw [norm_E_sq, norm_E_sq, norm_E_sq, ← Finset.sum_add_distrib]
  congr 1
  funext r
  unfold tPart fPart
  simp only [Pi.sub_apply]
  split_ifs <;> simp

/-- Two unit vectors accepted with probabilities `≥ 2/3` and `≤ 1/3` are at distance `≥ 1/3`. -/
lemma dist_lower (ψ φ : Reg n W → ℂ) (hψ : ‖E ψ‖ = 1) (hφ : ‖E φ‖ = 1)
    (hpψ : (2 : ℝ) / 3 ≤ ∑ r : Reg n W, if r.1 then ‖ψ r‖ ^ 2 else 0)
    (hpφ : (∑ r : Reg n W, if r.1 then ‖φ r‖ ^ 2 else 0) ≤ 1 / 3) :
    (1 : ℝ) / 3 ≤ ‖E (ψ - φ)‖ := by
  have hα : (2 : ℝ) / 3 ≤ ‖E (tPart ψ)‖ ^ 2 := by rw [norm_tPart_sq]; exact hpψ
  have hβ : ‖E (tPart φ)‖ ^ 2 ≤ 1 / 3 := by rw [norm_tPart_sq]; exact hpφ
  have hγ : ‖E (fPart ψ)‖ ^ 2 ≤ 1 / 3 := by
    have := norm_sq_split ψ
    rw [hψ] at this
    linarith
  have hδ : (2 : ℝ) / 3 ≤ ‖E (fPart φ)‖ ^ 2 := by
    have := norm_sq_split φ
    rw [hφ] at this
    linarith
  have h1 : ‖E (tPart ψ)‖ - ‖E (tPart φ)‖ ≤ ‖E (tPart ψ - tPart φ)‖ := by
    rw [E_sub]
    exact norm_sub_norm_le _ _
  have h2 : ‖E (fPart φ)‖ - ‖E (fPart ψ)‖ ≤ ‖E (fPart ψ - fPart φ)‖ := by
    rw [E_sub, norm_sub_rev]
    exact norm_sub_norm_le _ _
  have n1 := norm_nonneg (E (tPart ψ))
  have n2 := norm_nonneg (E (tPart φ))
  have n3 := norm_nonneg (E (fPart ψ))
  have n4 := norm_nonneg (E (fPart φ))
  have a1 : (0.8164 : ℝ) ≤ ‖E (tPart ψ)‖ := by nlinarith
  have a2 : ‖E (tPart φ)‖ ≤ (0.5775 : ℝ) := by nlinarith
  have a3 : ‖E (fPart ψ)‖ ≤ (0.5775 : ℝ) := by nlinarith
  have a4 : (0.8164 : ℝ) ≤ ‖E (fPart φ)‖ := by nlinarith
  have b1 : (0.2389 : ℝ) ≤ ‖E (tPart ψ - tPart φ)‖ := by linarith
  have b2 : (0.2389 : ℝ) ≤ ‖E (fPart ψ - fPart φ)‖ := by linarith
  have h9 : (1 : ℝ) / 9 ≤ ‖E (ψ - φ)‖ ^ 2 := by
    rw [norm_diff_split]
    nlinarith
  nlinarith [norm_nonneg (E (ψ - φ))]

end Lemma61Proof

open Lemma61Proof

theorem solution (n q t : ℕ) (Anc : Type) [Fintype Anc] [DecidableEq Anc] [Inhabited Anc]
    (A : QAlg n ((Fin q → Bool) × Anc)) (hS : numS A = t) (hU : numU A = t) (hA : SolvesSF A)
    (S U Δ : Finset (Cube n)) (hyes : (59 : ℝ) / 100 ≤ SF S U) (hΔ : Δ ⊆ S)
    (hno : SF Δ U ≤ (57 : ℝ) / 100) (w : Fin q → Bool) (hw : (2 : ℝ) / 3 ≤ accC A S U w) :
    1 / (36 * (t : ℝ) ^ 2) ≤ samplerSuccess A S U w Δ := by
  have hsound : accC A Δ U w ≤ 1 / 3 := (hA Δ U).2 hno w
  -- the initial vector is a unit vector
  have hunit : ‖E (initWit (n := n) (Anc := Anc) (basisW w))‖ = 1 := by
    apply eq_of_sq_eq (norm_nonneg _) zero_le_one
    rw [norm_E_sq, one_pow]
    rw [Finset.sum_eq_single (false, zeroC n, (w, default))]
    · simp [initWit, basisW]
    · rintro ⟨b, x, w', a⟩ - hne
      simp only [initWit, basisW]
      split_ifs with h1 h2
      · exfalso
        apply hne
        obtain ⟨hb, hx, ha⟩ := h1
        subst hb hx ha h2
        rfl
      · simp
      · simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  set ψ₀ := initWit (n := n) (Anc := Anc) (basisW w) with hψ₀
  set K := Finset.univ.filter (fun k : Fin A.T => A.toU k = false) with hKdef
  have hK : K.card = t := hS
  set m : Fin A.T → ℝ := fun k => ∑ x ∈ S \ Δ, prefixMass A U Δ w k x with hmdef
  have hpm : ∀ k x, 0 ≤ prefixMass A U Δ w k x := by
    intro k x
    unfold prefixMass
    positivity
  have hm0 : ∀ k, 0 ≤ m k := fun k => Finset.sum_nonneg fun x _ => hpm k x
  -- Step 1: the sampler succeeds with probability at least the average mass on `S ∖ Δ`
  have step1 : (1 / (t : ℝ)) * ∑ k ∈ K, m k ≤ samplerSuccess A S U w Δ := by
    unfold samplerSuccess
    have hy : ∀ y ∈ S \ Δ, (1 / (t : ℝ)) * ∑ k ∈ K, prefixMass A U Δ w k y ≤
        samplerDist A U w Δ y := by
      intro y hy
      have hyD : y ∉ Δ := (Finset.mem_sdiff.mp hy).2
      unfold samplerDist
      rw [hS]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro k _
      rw [if_neg hyD]
      have : 0 ≤ (if IsFirstNotIn Δ y then ∑ x ∈ Δ, prefixMass A U Δ w k x else 0) := by
        split_ifs
        · exact Finset.sum_nonneg fun x _ => hpm k x
        · exact le_refl 0
      linarith
    calc (1 / (t : ℝ)) * ∑ k ∈ K, m k
        = ∑ y ∈ S \ Δ, (1 / (t : ℝ)) * ∑ k ∈ K, prefixMass A U Δ w k y := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ ∑ y ∈ S \ Δ, samplerDist A U w Δ y := Finset.sum_le_sum hy
  -- Step 2: the hybrid argument
  have step2 : (1 : ℝ) / 3 ≤ ∑ k ∈ K, 2 * Real.sqrt (m k) := by
    have hd := dist_lower (finalState A (memF S) (memF U) ψ₀) (finalState A (memF Δ) (memF U) ψ₀)
      (by unfold finalState; rw [norm_stateBefore]; exact hunit)
      (by unfold finalState; rw [norm_stateBefore]; exact hunit) hw hsound
    have hh := hybrid A (memF S) (memF Δ) (memF U) ψ₀ A.T
    have hsum : ∑ k ∈ Finset.range A.T, defect A (memF S) (memF Δ) (memF U) ψ₀ k ≤
        ∑ k ∈ K, 2 * Real.sqrt (m k) := by
      rw [Finset.sum_range, hKdef, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro k _
      unfold defect
      rw [dif_pos k.isLt]
      split_ifs with h1 h2 h2
      · positivity
      · exact le_refl 0
      · have hsq := defect_sq_le (W := (Fin q → Bool) × Anc) S Δ hΔ
          (stateBefore A (memF Δ) (memF U) ψ₀ k)
        have hmk : m k = ∑ x ∈ S \ Δ, ∑ b : Bool, ∑ z : (Fin q → Bool) × Anc,
            ‖stateBefore A (memF Δ) (memF U) ψ₀ k (b, x, z)‖ ^ 2 := rfl
        rw [← hmk] at hsq
        have h4 : 2 * Real.sqrt (m k) = Real.sqrt (4 * m k) := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
        rw [h4]
        exact Real.le_sqrt_of_sq_le hsq
      · exfalso
        cases hk : A.toU k <;> simp_all
    unfold finalState at hd
    linarith
  -- Step 3: Cauchy–Schwarz
  have step3 : (∑ k ∈ K, Real.sqrt (m k)) ^ 2 ≤ (t : ℝ) * ∑ k ∈ K, m k := by
    have cs := Finset.sum_mul_sq_le_sq_mul_sq K (fun _ => (1 : ℝ)) (fun k => Real.sqrt (m k))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at cs
    rw [hK] at cs
    have : ∑ k ∈ K, Real.sqrt (m k) ^ 2 = ∑ k ∈ K, m k :=
      Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hm0 k)
    rw [this] at cs
    exact cs
  -- conclusion
  have hsqrt : (1 : ℝ) / 6 ≤ ∑ k ∈ K, Real.sqrt (m k) := by
    rw [← Finset.mul_sum] at step2
    linarith
  have hsum_pos : (1 : ℝ) / 36 ≤ (t : ℝ) * ∑ k ∈ K, m k := by
    have h0 : (0 : ℝ) ≤ 1 / 6 := by norm_num
    nlinarith
  have ht : (0 : ℝ) < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · exfalso
      rw [h] at hsum_pos
      norm_num at hsum_pos
    · exact_mod_cast h
  calc 1 / (36 * (t : ℝ) ^ 2) ≤ (1 / (t : ℝ)) * ∑ k ∈ K, m k := by
        rw [div_le_iff₀ (by positivity)]
        calc (1 : ℝ) = 36 * (1 / 36) := by norm_num
          _ ≤ 36 * ((t : ℝ) * ∑ k ∈ K, m k) := by linarith
          _ = (1 / (t : ℝ) * ∑ k ∈ K, m k) * (36 * (t : ℝ) ^ 2) := by
              field_simp
    _ ≤ samplerSuccess A S U w Δ := step1
