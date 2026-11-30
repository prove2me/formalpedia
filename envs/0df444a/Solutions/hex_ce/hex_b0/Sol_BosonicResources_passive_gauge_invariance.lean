-- Prove2me | solution 1 for BosonicResources.passive_gauge_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T07:42:04.058045+00:00
-- url     : https://prove2.me/submissions/8cefa030-4d03-4649-8f0b-8bb821061191

import Mathlib
import Definitions.hex_4a.hex_f7.Def_BosonicLearn_IsPassive

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14
  (GaussianAt CompleteMoments oscillatorCharacteristic oscillatorWeylKernel meanForm varianceForm)

/-!
# Passive Gaussian states have zero mean and a gauge-invariant covariance matrix

Proof outline.  Let `J` be the quarter turn of phase space, `(Jξ)(q_j) = -ξ(p_j)`, `(Jξ)(p_j) = ξ(q_j)`.

1. The Weyl argument of mode `j` at `Jξ` is `i` times the Weyl argument at `ξ`, and the finite Fock-matrix formula of
   the displacement operator gives `⟨m|D(iz)|k⟩ = i^m (-i)^k ⟨m|D(z)|k⟩`.  Hence
   `⟨u|W(Jξ)|v⟩ = i^{|u|} (-i)^{|v|} ⟨u|W(ξ)|v⟩`.
2. If `ρ` is block diagonal in the total photon number, every term `ρ(u,v) ⟨v|W(Jξ)|u⟩` of the double series defining
   the characteristic function equals the corresponding term for `ξ`; so `χ_ρ(Jξ) = χ_ρ(ξ)`.
3. For a Gaussian state `χ_ρ(ξ) = exp(-q(ξ)/4 + i m(ξ))`.  Taking absolute values gives `q(Jξ) = q(ξ)`; applying the
   invariance twice (`J² = -1`) gives `e^{i m(ξ)} = e^{-i m(ξ)}` for all `ξ`, which forces `m = 0`, i.e. zero mean.
4. Polarising `q ∘ J = q` (the covariance matrix is symmetric) gives `B(Jξ, Jη) = B(ξ, η)`; on the basis vectors this
   reads `γ_{q_j q_k} = γ_{p_j p_k}` and `γ_{q_j p_k} = -γ_{p_j q_k}`.
-/

/-! ### Step 1: quarter rotation of the displacement matrix -/

/-- `⟨m|D(iz)|k⟩ = i^m (-i)^k ⟨m|D(z)|k⟩`: the displacement by `iz` is the displacement by `z` conjugated with the
phase rotation `e^{i(π/2) n̂}`. -/
private lemma displacementMatrix_I_mul (z : ℂ) (m k : ℕ) :
    displacementMatrix (Complex.I * z) m k =
      Complex.I ^ m * (-Complex.I) ^ k * displacementMatrix z m k := by
  unfold displacementMatrix
  have hns : Complex.normSq (Complex.I * z) = Complex.normSq z := by
    rw [map_mul, Complex.normSq_I, one_mul]
  rw [hns, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ min m k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hjm : j ≤ m := le_trans hj' (min_le_left _ _)
  have hjk : j ≤ k := le_trans hj' (min_le_right _ _)
  have hI : Complex.I ^ j * (-Complex.I) ^ j = 1 := by
    rw [← mul_pow]; simp
  have hm : Complex.I ^ m = Complex.I ^ (m - j) * Complex.I ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjm]
  have hk : (-Complex.I) ^ k = (-Complex.I) ^ (k - j) * (-Complex.I) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjk]
  have h1 : Complex.I ^ m * (-Complex.I) ^ k =
      Complex.I ^ (m - j) * (-Complex.I) ^ (k - j) := by
    rw [hm, hk]
    calc Complex.I ^ (m - j) * Complex.I ^ j * ((-Complex.I) ^ (k - j) * (-Complex.I) ^ j)
        = Complex.I ^ (m - j) * (-Complex.I) ^ (k - j) *
            (Complex.I ^ j * (-Complex.I) ^ j) := by ring
      _ = Complex.I ^ (m - j) * (-Complex.I) ^ (k - j) := by rw [hI, mul_one]
  have h2 : -star (Complex.I * z) = (-Complex.I) * (-star z) := by
    simp
  rw [h2, mul_pow, mul_pow, h1]
  ring

/-! ### Step 2: the quarter turn of phase space -/

/-- The quarter turn `J` of phase space: `(Jξ)(j,0) = -ξ(j,1)`, `(Jξ)(j,1) = ξ(j,0)`. -/
private noncomputable def quarterTurn {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) : Fin n × Fin 2 → ℝ :=
  fun a => if a.2 = 0 then -ξ (a.1, 1) else ξ (a.1, 0)

private lemma quarterTurn_zero {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) (j : Fin n) :
    quarterTurn ξ (j, 0) = -ξ (j, 1) := by simp [quarterTurn]

private lemma quarterTurn_one {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) (j : Fin n) :
    quarterTurn ξ (j, 1) = ξ (j, 0) := by simp [quarterTurn]

/-- Two phase-space vectors agree as soon as they agree on all `q`- and all `p`-coordinates. -/
private lemma quadrature_ext {n : ℕ} {ξ η : Fin n × Fin 2 → ℝ}
    (h0 : ∀ j, ξ (j, 0) = η (j, 0)) (h1 : ∀ j, ξ (j, 1) = η (j, 1)) : ξ = η := by
  funext a
  obtain ⟨j, s⟩ := a
  revert s
  rw [Fin.forall_fin_two]
  exact ⟨h0 j, h1 j⟩

/-- `J² = -1`. -/
private lemma quarterTurn_quarterTurn {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) :
    quarterTurn (quarterTurn ξ) = -ξ := by
  refine quadrature_ext (fun j => ?_) (fun j => ?_)
  · rw [quarterTurn_zero, quarterTurn_one, Pi.neg_apply]
  · rw [quarterTurn_one, quarterTurn_zero, Pi.neg_apply]

/-- `J` is additive. -/
private lemma quarterTurn_add {n : ℕ} (ξ η : Fin n × Fin 2 → ℝ) :
    quarterTurn (ξ + η) = quarterTurn ξ + quarterTurn η := by
  refine quadrature_ext (fun j => ?_) (fun j => ?_)
  · rw [Pi.add_apply, quarterTurn_zero, quarterTurn_zero, quarterTurn_zero, Pi.add_apply, neg_add]
  · rw [Pi.add_apply, quarterTurn_one, quarterTurn_one, quarterTurn_one, Pi.add_apply]

/-- `J e_{(j,0)} = e_{(j,1)}`. -/
private lemma quarterTurn_single_zero {n : ℕ} (j : Fin n) :
    quarterTurn (Pi.single (j, (0 : Fin 2)) (1 : ℝ)) = Pi.single (j, (1 : Fin 2)) (1 : ℝ) := by
  refine quadrature_ext (fun k => ?_) (fun k => ?_)
  · rw [quarterTurn_zero]
    simp
  · rw [quarterTurn_one]
    simp [Pi.single_apply]

/-- `J e_{(j,1)} = -e_{(j,0)}`. -/
private lemma quarterTurn_single_one {n : ℕ} (j : Fin n) :
    quarterTurn (Pi.single (j, (1 : Fin 2)) (1 : ℝ)) = -Pi.single (j, (0 : Fin 2)) (1 : ℝ) := by
  refine quadrature_ext (fun k => ?_) (fun k => ?_)
  · rw [quarterTurn_zero]
    simp [Pi.single_apply]
  · rw [quarterTurn_one]
    simp

/-- The Weyl kernel at the rotated argument: `⟨u|W(Jξ)|v⟩ = i^{|u|} (-i)^{|v|} ⟨u|W(ξ)|v⟩`. -/
private lemma weylKernel_quarterTurn {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) (u v : Occupation (Fin n)) :
    oscillatorWeylKernel (quarterTurn ξ) u v =
      Complex.I ^ (∑ i, u i) * (-Complex.I) ^ (∑ i, v i) * oscillatorWeylKernel ξ u v := by
  unfold oscillatorWeylKernel
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← displacementMatrix_I_mul]
  congr 1
  rw [quarterTurn_zero, quarterTurn_one, ← mul_div_assoc]
  congr 1
  push_cast
  linear_combination (-(ξ (j, 0) : ℂ)) * Complex.I_mul_I

/-- The characteristic function of a kernel that is block diagonal in the total photon number is invariant under
the quarter turn: the two double series agree term by term. -/
private lemma characteristic_quarterTurn {n : ℕ}
    (rho : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (hpass : ∀ u v : Occupation (Fin n), ∑ i, u i ≠ ∑ i, v i → rho u v = 0)
    (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic rho (quarterTurn ξ) = oscillatorCharacteristic rho ξ := by
  unfold oscillatorCharacteristic
  refine tsum_congr fun u => tsum_congr fun v => ?_
  by_cases h : ∑ i, u i = ∑ i, v i
  · rw [weylKernel_quarterTurn, h, ← mul_pow]
    simp
  · rw [hpass u v h, zero_mul, zero_mul]

/-! ### Step 3: consequences for the Gaussian form -/

private lemma varianceForm_neg {n : ℕ} (γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (ξ : Fin n × Fin 2 → ℝ) : varianceForm γ (-ξ) = varianceForm γ ξ := by
  simp [varianceForm]

private lemma meanForm_neg {n : ℕ} (d ξ : Fin n × Fin 2 → ℝ) :
    meanForm d (-ξ) = -meanForm d ξ := by
  simp [meanForm]

/-- The covariance quadratic form is invariant under the quarter turn (compare absolute values of the two
Gaussian characteristic functions). -/
private lemma varianceForm_quarterTurn {n : ℕ}
    {rho : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ}
    (hpass : ∀ u v : Occupation (Fin n), ∑ i, u i ≠ ∑ i, v i → rho u v = 0)
    {d : Fin n × Fin 2 → ℝ} {γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    (hchar : ∀ ξ : Fin n × Fin 2 → ℝ, oscillatorCharacteristic rho ξ = Complex.exp
      (((-varianceForm γ ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm d ξ : ℂ)))
    (ξ : Fin n × Fin 2 → ℝ) :
    varianceForm γ (quarterTurn ξ) = varianceForm γ ξ := by
  have h := characteristic_quarterTurn rho hpass ξ
  rw [hchar, hchar] at h
  have h' := congrArg norm h
  rw [Complex.norm_exp, Complex.norm_exp] at h'
  have h'' := Real.exp_injective h'
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at h''
  linarith

/-- The mean pairing `m(ξ) = ξ·d` satisfies `e^{i m(ξ)} = e^{-i m(ξ)}` for every `ξ` (apply the invariance twice and
use `J² = -1`, `q(-ξ) = q(ξ)`, `m(-ξ) = -m(ξ)`). -/
private lemma exp_meanForm_eq {n : ℕ}
    {rho : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ}
    (hpass : ∀ u v : Occupation (Fin n), ∑ i, u i ≠ ∑ i, v i → rho u v = 0)
    {d : Fin n × Fin 2 → ℝ} {γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    (hchar : ∀ ξ : Fin n × Fin 2 → ℝ, oscillatorCharacteristic rho ξ = Complex.exp
      (((-varianceForm γ ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm d ξ : ℂ)))
    (ξ : Fin n × Fin 2 → ℝ) :
    Complex.exp (Complex.I * (meanForm d ξ : ℂ)) =
      Complex.exp (-(Complex.I * (meanForm d ξ : ℂ))) := by
  have h := characteristic_quarterTurn rho hpass (quarterTurn ξ)
  rw [characteristic_quarterTurn rho hpass ξ, quarterTurn_quarterTurn, hchar, hchar,
    varianceForm_neg, meanForm_neg, Complex.exp_add, Complex.exp_add] at h
  have h2 := mul_left_cancel₀ (Complex.exp_ne_zero _) h
  rw [← h2]
  congr 1
  push_cast
  ring

/-- The mean vanishes: if `d a ≠ 0`, the vector `ξ = (π / (2 d a)) e_a` has `m(ξ) = π/2`, and
`e^{iπ/2} = i ≠ -i = e^{-iπ/2}`. -/
private lemma mean_eq_zero {n : ℕ}
    {rho : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ}
    (hpass : ∀ u v : Occupation (Fin n), ∑ i, u i ≠ ∑ i, v i → rho u v = 0)
    {d : Fin n × Fin 2 → ℝ} {γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    (hchar : ∀ ξ : Fin n × Fin 2 → ℝ, oscillatorCharacteristic rho ξ = Complex.exp
      (((-varianceForm γ ξ / 4 : ℝ) : ℂ) + Complex.I * (meanForm d ξ : ℂ))) :
    d = 0 := by
  funext a
  by_contra hne
  have hne' : d a ≠ 0 := hne
  have hm : meanForm d (Pi.single a (Real.pi / (2 * d a))) = Real.pi / 2 := by
    simp only [meanForm, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    field_simp
  have h := exp_meanForm_eq hpass hchar (Pi.single a (Real.pi / (2 * d a)))
  rw [hm] at h
  have a1 : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  have a2 : -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -(Real.pi : ℂ) / 2 * Complex.I := by
    push_cast
    ring
  rw [a2, a1, Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I] at h
  exact Complex.I_ne_zero (by linear_combination (1 / 2 : ℂ) * h)

/-! ### Step 4: polarisation -/

/-- The bilinear form `B(ξ, η) = ∑ ξ_a γ_ab η_b` of the covariance matrix; `varianceForm γ ξ = B(ξ, ξ)`. -/
private noncomputable def bilForm {n : ℕ} (γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (ξ η : Fin n × Fin 2 → ℝ) : ℝ :=
  ∑ a, ∑ b, ξ a * γ a b * η b

private lemma varianceForm_add {n : ℕ} (γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (ξ η : Fin n × Fin 2 → ℝ) :
    varianceForm γ (ξ + η) =
      varianceForm γ ξ + bilForm γ ξ η + bilForm γ η ξ + varianceForm γ η := by
  simp only [varianceForm, bilForm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private lemma bilForm_comm {n : ℕ} {γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    (hγ : γ.transpose = γ) (ξ η : Fin n × Fin 2 → ℝ) : bilForm γ η ξ = bilForm γ ξ η := by
  unfold bilForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hab : γ b a = γ a b := by
    have := congrFun (congrFun hγ a) b
    simpa [Matrix.transpose_apply] using this
  rw [hab]
  ring

private lemma bilForm_single {n : ℕ} (γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (a b : Fin n × Fin 2) : bilForm γ (Pi.single a 1) (Pi.single b 1) = γ a b := by
  simp [bilForm, Pi.single_apply]

private lemma bilForm_neg_right {n : ℕ} (γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (ξ η : Fin n × Fin 2 → ℝ) : bilForm γ ξ (-η) = -bilForm γ ξ η := by
  simp [bilForm]

/-- Polarisation: the symmetric bilinear form `B` is invariant under the additive map `J`, because its quadratic
form is. -/
private lemma bilForm_quarterTurn {n : ℕ} {γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ}
    (hγ : γ.transpose = γ)
    (hq : ∀ ξ : Fin n × Fin 2 → ℝ, varianceForm γ (quarterTurn ξ) = varianceForm γ ξ)
    (ξ η : Fin n × Fin 2 → ℝ) :
    bilForm γ (quarterTurn ξ) (quarterTurn η) = bilForm γ ξ η := by
  have h1 := varianceForm_add γ ξ η
  have h2 := varianceForm_add γ (quarterTurn ξ) (quarterTurn η)
  rw [← quarterTurn_add, hq, hq, hq, bilForm_comm hγ (quarterTurn ξ) (quarterTurn η)] at h2
  rw [bilForm_comm hγ ξ η] at h1
  linarith

/-! ### Assembly -/

/-- The statement in the interleaved conventions of `GaussianAt`: for a kernel that is block diagonal in the total
photon number and Gaussian with mean `d` and (full anticommutator) covariance `γ`, the mean vanishes and
`γ_{q_j q_k} = γ_{p_j p_k}`, `γ_{q_j p_k} = -γ_{p_j q_k}`. -/
private theorem gauge_core {n : ℕ} (rho : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (hpass : ∀ u v : Occupation (Fin n), ∑ i, u i ≠ ∑ i, v i → rho u v = 0)
    (d : Fin n × Fin 2 → ℝ) (γ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ)
    (hG : GaussianAt rho d γ) :
    d = 0 ∧ (∀ j k : Fin n, γ (j, 0) (k, 0) = γ (j, 1) (k, 1)) ∧
      (∀ j k : Fin n, γ (j, 0) (k, 1) = -γ (j, 1) (k, 0)) := by
  obtain ⟨⟨-, hsymm, -, -⟩, hchar⟩ := hG
  have hq := varianceForm_quarterTurn hpass hchar
  refine ⟨mean_eq_zero hpass hchar, fun j k => ?_, fun j k => ?_⟩
  · have h := bilForm_quarterTurn hsymm hq (Pi.single (j, (0 : Fin 2)) 1)
      (Pi.single (k, (0 : Fin 2)) 1)
    rw [quarterTurn_single_zero, quarterTurn_single_zero, bilForm_single, bilForm_single] at h
    exact h.symm
  · have h := bilForm_quarterTurn hsymm hq (Pi.single (j, (0 : Fin 2)) 1)
      (Pi.single (k, (1 : Fin 2)) 1)
    rw [quarterTurn_single_zero, quarterTurn_single_one, bilForm_neg_right, bilForm_single,
      bilForm_single] at h
    exact h.symm

theorem solution {n : ℕ} (ρ : State (Occupation (Fin n))) (hρ : IsPassive ρ)
    (μ : Fin n ⊕ Fin n → ℝ) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hG : IsGaussianState ρ μ S) :
    μ = 0 ∧
      (∀ j k : Fin n, S (Sum.inl j) (Sum.inl k) = S (Sum.inr j) (Sum.inr k)) ∧
      (∀ j k : Fin n, S (Sum.inl j) (Sum.inr k) = -S (Sum.inr j) (Sum.inl k)) := by
  obtain ⟨hd, hqq, hqp⟩ := gauge_core ρ.coefficients hρ.2 _ _ hG
  refine ⟨?_, fun j k => ?_, fun j k => ?_⟩
  · funext x
    rcases x with j | j
    · simpa using congrFun hd (j, 0)
    · simpa using congrFun hd (j, 1)
  · have h := hqq j k
    simp only [if_true, one_ne_zero, if_false] at h
    linarith
  · have h := hqp j k
    simp only [if_true, one_ne_zero, if_false] at h
    linarith
