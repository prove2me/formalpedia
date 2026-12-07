-- Prove2me | solution 1 for MarkovEntanglementExact.Supplement.tv_entanglement_bound
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:44:41.037706+00:00
-- url     : https://prove2.me/submissions/aa631128-c93c-4bf7-adcf-66173ea4f9dc

import Mathlib
import Definitions.hex_82.hex_7f.Def_markov_entanglement
import Definitions.hex_a4.hex_8a.Def_MarkovEntanglementExact_IsSeparableWitness
import Definitions.hex_23.hex_f9.Def_MarkovEntanglementExact_IsOccupancy
import Definitions.hex_5d.hex_0d.Def_MarkovEntanglementExact_Supplement_tvEntanglement

open scoped BigOperators
open MarkovEntanglement

open MarkovEntanglementExact
open MarkovEntanglementExact.Supplement

/-- **Theorem 3** (entanglement measured by total variation). Let `P` be a transition matrix on
the joint state-action pairs of two agents, `E(P) = min_{P′ ∈ P_SEP} ‖P − P′‖_TV`, `μ` an
occupancy with positive agent marginals and `P^π_A`, `P^π_B` the local transitions of Eq. (2).

1. For every optimal solution `Q = Σ_j x_j P^(j)_A ⊗ P^(j)_B ∈ P_SEP` of Eq. (4):
   `‖P^π_A − Σ_j x_j P^(j)_A‖_TV ≤ E(P)` and `‖P^π_B − Σ_j x_j P^(j)_B‖_TV ≤ E(P)`.
2. For `0 ≤ γ < 1` and local rewards with `|r_A| ≤ r^A_max`, `|r_B| ≤ r^B_max`, the global
   Q-value `Q_AB` of `P` for `r_A ⊗ e + e ⊗ r_B` and the local Q-values `Q_A`, `Q_B` of
   `P^π_A`, `P^π_B` satisfy, at every joint pair,
   `|Q_AB − (Q_A ⊗ e + e ⊗ Q_B)| ≤ 4γ E(P)(r^A_max + r^B_max)/(1 − γ)²`.

Source: Chen & Peng, Multi-agent Markov Entanglement, arXiv:2506.02385v3, Theorem 3, p.15.

**Formalization Note.** `P` is any transition matrix on `XA × XB` (finite types of agent
state-action pairs, possibly of different sizes); the MDP-induced `P^π_AB` is an instance
(published `inducedMatrix_isTransitionMatrix`). `μ` need not be stationary or unique; positivity
is on agent marginals only (`IsOccupancy`). Local transitions are given by the multiplicative
form of Eq. (2) (`IsLocalTransitionA/B`), Q-values as solutions of the Bellman equation
(`IsBellmanQ`). The optimal solution is quantified universally; the vector `‖·‖∞` bound is stated
at every joint pair. -/
theorem solution
    {XA XB : Type*} [Fintype XA] [Fintype XB] [DecidableEq XA] [DecidableEq XB]
    (P : Matrix (XA × XB) (XA × XB) ℝ) (hP : IsTransitionMatrix P)
    (μ : XA × XB → ℝ) (hμ : IsOccupancy μ)
    (PπA : Matrix XA XA ℝ) (PπB : Matrix XB XB ℝ)
    (hPπA : IsLocalTransitionA P μ PπA) (hPπB : IsLocalTransitionB P μ PπB) :
    (∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
        (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
        IsSeparableWitness Q K x PAj PBj → IsTransitionMatrix Q →
        tvDist P Q = tvEntanglement P →
          tvDist PπA (∑ k, x k • PAj k) ≤ tvEntanglement P ∧
          tvDist PπB (∑ k, x k • PBj k) ≤ tvEntanglement P) ∧
    ∀ (γ : ℝ), 0 ≤ γ → γ < 1 →
      ∀ (rA : XA → ℝ) (rB : XB → ℝ) (rAmax rBmax : ℝ),
        (∀ a, |rA a| ≤ rAmax) → (∀ b, |rB b| ≤ rBmax) →
        ∀ (QAB : XA × XB → ℝ) (QA : XA → ℝ) (QB : XB → ℝ),
          IsBellmanQ P (fun p => rA p.1 + rB p.2) γ QAB →
          IsBellmanQ PπA rA γ QA → IsBellmanQ PπB rB γ QB →
          ∀ p : XA × XB, |QAB p - (QA p.1 + QB p.2)| ≤
            4 * γ * tvEntanglement P * (rAmax + rBmax) / (1 - γ) ^ 2 := by
              classical
              obtain ⟨hμnn, hμsum, hmA, hmB⟩ := hμ
              have hneA : Nonempty XA := by
                by_contra h
                rw [not_nonempty_iff] at h
                simp at hμsum
              have hneB : Nonempty XB := by
                by_contra h
                rw [not_nonempty_iff] at h
                simp at hμsum
              have rowle : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (p : XA × XB),
                  ∑ q, |P p q - Q p q| ≤ 2 * tvDist P Q := by
                intro Q p
                have : (1/2:ℝ) * ∑ q, |P p q - Q p q| ≤ tvDist P Q := by
                  unfold tvDist
                  exact le_ciSup (f := fun i => (1/2:ℝ) * ∑ j, |P i j - Q i j|) (Set.finite_range _).bddAbove p
                linarith
              have margA : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (a : XA) (b : XB),
                  ∑ a', |∑ b', P (a,b) (a',b') - ∑ b', Q (a,b) (a',b')| ≤ 2 * tvDist P Q := by
                intro Q a b
                calc ∑ a', |∑ b', P (a,b) (a',b') - ∑ b', Q (a,b) (a',b')|
                    ≤ ∑ a', ∑ b', |P (a,b) (a',b') - Q (a,b) (a',b')| := by
                      apply Finset.sum_le_sum; intro a' _
                      rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
                  _ = ∑ q, |P (a,b) q - Q (a,b) q| := by rw [Fintype.sum_prod_type]
                  _ ≤ _ := rowle Q (a,b)
              have margB : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (a : XA) (b : XB),
                  ∑ b', |∑ a', P (a,b) (a',b') - ∑ a', Q (a,b) (a',b')| ≤ 2 * tvDist P Q := by
                intro Q a b
                calc ∑ b', |∑ a', P (a,b) (a',b') - ∑ a', Q (a,b) (a',b')|
                    ≤ ∑ b', ∑ a', |P (a,b) (a',b') - Q (a,b) (a',b')| := by
                      apply Finset.sum_le_sum; intro b' _
                      rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
                  _ = ∑ q, |P (a,b) q - Q (a,b) q| := by rw [Fintype.sum_prod_type_right]
                  _ ≤ _ := rowle Q (a,b)
              have witA : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
                  (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
                  IsSeparableWitness Q K x PAj PBj → ∀ a b a',
                    ∑ b', Q (a,b) (a',b') = ∑ k, x k * PAj k a a' := by
                intro Q K x PAj PBj hW a b a'
                obtain ⟨hA, hB, hx, hQ⟩ := hW
                subst hQ
                simp only [Matrix.sum_apply, Matrix.smul_apply, tensorProd, smul_eq_mul]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _
                rw [← Finset.mul_sum, ← Finset.mul_sum, (hB k).2 b, mul_one]
              have witB : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
                  (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
                  IsSeparableWitness Q K x PAj PBj → ∀ a b b',
                    ∑ a', Q (a,b) (a',b') = ∑ k, x k * PBj k b b' := by
                intro Q K x PAj PBj hW a b b'
                obtain ⟨hA, hB, hx, hQ⟩ := hW
                subst hQ
                simp only [Matrix.sum_apply, Matrix.smul_apply, tensorProd, smul_eq_mul]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro k _
                rw [← Finset.mul_sum, ← Finset.sum_mul, (hA k).2 a, one_mul]
              have locA : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
                  (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
                  IsSeparableWitness Q K x PAj PBj → ∀ a,
                    ∑ a', |PπA a a' - ∑ k, x k * PAj k a a'| ≤ 2 * tvDist P Q := by
                intro Q K x PAj PBj hW a
                have hm := hmA a
                have key : ∀ a', marginalA μ a * |PπA a a' - ∑ k, x k * PAj k a a'| ≤
                    ∑ b, μ (a,b) * |∑ b', P (a,b) (a',b') - ∑ b', Q (a,b) (a',b')| := by
                  intro a'
                  rw [← abs_of_pos hm, ← abs_mul, mul_sub, hPπA a a']
                  have : marginalA μ a * ∑ k, x k * PAj k a a' = ∑ b, μ (a,b) * ∑ b', Q (a,b) (a',b') := by
                    simp only [witA Q K x PAj PBj hW a _ a']
                    unfold marginalA; rw [Finset.sum_mul]
                  rw [this, ← Finset.sum_sub_distrib]
                  calc _ ≤ ∑ b, |μ (a,b) * ∑ b', P (a,b) (a',b') - μ (a,b) * ∑ b', Q (a,b) (a',b')| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ = _ := by
                      apply Finset.sum_congr rfl; intro b _
                      rw [← mul_sub, abs_mul, abs_of_nonneg (hμnn _)]
                have hsum : marginalA μ a * ∑ a', |PπA a a' - ∑ k, x k * PAj k a a'| ≤
                    marginalA μ a * (2 * tvDist P Q) := by
                  calc _ = ∑ a', marginalA μ a * |PπA a a' - ∑ k, x k * PAj k a a'| := Finset.mul_sum _ _ _
                    _ ≤ ∑ a', ∑ b, μ (a,b) * |∑ b', P (a,b) (a',b') - ∑ b', Q (a,b) (a',b')| :=
                        Finset.sum_le_sum (fun a' _ => key a')
                    _ = ∑ b, μ (a,b) * ∑ a', |∑ b', P (a,b) (a',b') - ∑ b', Q (a,b) (a',b')| := by
                        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
                    _ ≤ ∑ b, μ (a,b) * (2 * tvDist P Q) :=
                        Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (margA Q a b) (hμnn _))
                    _ = _ := by unfold marginalA; rw [Finset.sum_mul]
                exact le_of_mul_le_mul_left hsum hm
              have locB : ∀ (Q : Matrix (XA × XB) (XA × XB) ℝ) (K : ℕ) (x : Fin K → ℝ)
                  (PAj : Fin K → Matrix XA XA ℝ) (PBj : Fin K → Matrix XB XB ℝ),
                  IsSeparableWitness Q K x PAj PBj → ∀ b,
                    ∑ b', |PπB b b' - ∑ k, x k * PBj k b b'| ≤ 2 * tvDist P Q := by
                intro Q K x PAj PBj hW b
                have hm := hmB b
                have key : ∀ b', marginalB μ b * |PπB b b' - ∑ k, x k * PBj k b b'| ≤
                    ∑ a, μ (a,b) * |∑ a', P (a,b) (a',b') - ∑ a', Q (a,b) (a',b')| := by
                  intro b'
                  rw [← abs_of_pos hm, ← abs_mul, mul_sub, hPπB b b']
                  have : marginalB μ b * ∑ k, x k * PBj k b b' = ∑ a, μ (a,b) * ∑ a', Q (a,b) (a',b') := by
                    simp only [witB Q K x PAj PBj hW _ b b']
                    unfold marginalB; rw [Finset.sum_mul]
                  rw [this, ← Finset.sum_sub_distrib]
                  calc _ ≤ ∑ a, |μ (a,b) * ∑ a', P (a,b) (a',b') - μ (a,b) * ∑ a', Q (a,b) (a',b')| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ = _ := by
                      apply Finset.sum_congr rfl; intro a _
                      rw [← mul_sub, abs_mul, abs_of_nonneg (hμnn _)]
                have hsum : marginalB μ b * ∑ b', |PπB b b' - ∑ k, x k * PBj k b b'| ≤
                    marginalB μ b * (2 * tvDist P Q) := by
                  calc _ = ∑ b', marginalB μ b * |PπB b b' - ∑ k, x k * PBj k b b'| := Finset.mul_sum _ _ _
                    _ ≤ ∑ b', ∑ a, μ (a,b) * |∑ a', P (a,b) (a',b') - ∑ a', Q (a,b) (a',b')| :=
                        Finset.sum_le_sum (fun b' _ => key b')
                    _ = ∑ a, μ (a,b) * ∑ b', |∑ a', P (a,b) (a',b') - ∑ a', Q (a,b) (a',b')| := by
                        rw [Finset.sum_comm]; simp only [Finset.mul_sum]
                    _ ≤ ∑ a, μ (a,b) * (2 * tvDist P Q) :=
                        Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (margB Q a b) (hμnn _))
                    _ = _ := by unfold marginalB; rw [Finset.sum_mul]
                exact le_of_mul_le_mul_left hsum hm
              refine ⟨?_, ?_⟩
              · intro Q K x PAj PBj hW hQ hE
                rw [← hE]
                constructor
                · refine ciSup_le (fun a => ?_)
                  have := locA Q K x PAj PBj hW a
                  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
                  linarith
                · refine ciSup_le (fun b => ?_)
                  have := locB Q K x PAj PBj hW b
                  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
                  linarith
              · intro γ hγ hγ1 rA rB rAmax rBmax hrA hrB QAB QA QB hQAB hQA hQB p
                have h1γ : 0 < 1 - γ := by linarith
                have a0 : XA := Classical.choice hneA
                have b0 : XB := Classical.choice hneB
                have hrA0 : 0 ≤ rAmax := le_trans (abs_nonneg _) (hrA a0)
                have hrB0 : 0 ≤ rBmax := le_trans (abs_nonneg _) (hrB b0)
                have PπA_nn : ∀ a a', 0 ≤ PπA a a' := by
                  intro a a'
                  have : 0 ≤ marginalA μ a * PπA a a' := by
                    rw [hPπA a a']
                    exact Finset.sum_nonneg (fun b _ => mul_nonneg (hμnn _)
                      (Finset.sum_nonneg (fun b' _ => hP.1 _ _)))
                  exact (mul_nonneg_iff_of_pos_left (hmA a)).mp this
                have PπB_nn : ∀ b b', 0 ≤ PπB b b' := by
                  intro b b'
                  have : 0 ≤ marginalB μ b * PπB b b' := by
                    rw [hPπB b b']
                    exact Finset.sum_nonneg (fun a _ => mul_nonneg (hμnn _)
                      (Finset.sum_nonneg (fun a' _ => hP.1 _ _)))
                  exact (mul_nonneg_iff_of_pos_left (hmB b)).mp this
                have PπA_sum : ∀ a, ∑ a', PπA a a' = 1 := by
                  intro a
                  have : marginalA μ a * ∑ a', PπA a a' = marginalA μ a * 1 := by
                    rw [Finset.mul_sum]; simp only [hPπA a]
                    rw [Finset.sum_comm, mul_one]; unfold marginalA
                    apply Finset.sum_congr rfl; intro b _
                    rw [← Finset.mul_sum]
                    rw [show (∑ a', ∑ b', P (a,b) (a',b')) = 1 from by
                      rw [← hP.2 (a,b), Fintype.sum_prod_type], mul_one]
                  exact mul_left_cancel₀ (hmA a).ne' this
                have PπB_sum : ∀ b, ∑ b', PπB b b' = 1 := by
                  intro b
                  have : marginalB μ b * ∑ b', PπB b b' = marginalB μ b * 1 := by
                    rw [Finset.mul_sum]; simp only [hPπB b]
                    rw [Finset.sum_comm, mul_one]; unfold marginalB
                    apply Finset.sum_congr rfl; intro a _
                    rw [← Finset.mul_sum]
                    rw [show (∑ b', ∑ a', P (a,b) (a',b')) = 1 from by
                      rw [← hP.2 (a,b), Fintype.sum_prod_type_right], mul_one]
                  exact mul_left_cancel₀ (hmB b).ne' this
                have hQAb : ∀ a, |QA a| ≤ rAmax / (1 - γ) := by
                  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun a => |QA a|)
                  have hs : |∑ j, PπA i0 j * QA j| ≤ |QA i0| := by
                    calc _ ≤ ∑ j, |PπA i0 j * QA j| := Finset.abs_sum_le_sum_abs _ _
                      _ = ∑ j, PπA i0 j * |QA j| := by
                          apply Finset.sum_congr rfl; intro j _; rw [abs_mul, abs_of_nonneg (PπA_nn i0 j)]
                      _ ≤ ∑ j, PπA i0 j * |QA i0| :=
                          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hi0 j) (PπA_nn i0 j))
                      _ = |QA i0| := by rw [← Finset.sum_mul, PπA_sum i0, one_mul]
                  have h1 : |QA i0| ≤ rAmax + γ * |QA i0| := by
                    calc |QA i0| = |rA i0 + γ * ∑ j, PπA i0 j * QA j| := by rw [← hQA i0]
                      _ ≤ |rA i0| + |γ * ∑ j, PπA i0 j * QA j| := abs_add_le _ _
                      _ = |rA i0| + γ * |∑ j, PπA i0 j * QA j| := by rw [abs_mul, abs_of_nonneg hγ]
                      _ ≤ rAmax + γ * |QA i0| := by gcongr; exact hrA i0
                  intro a
                  rw [le_div_iff₀ h1γ]
                  nlinarith [mul_le_mul_of_nonneg_right (hi0 a) h1γ.le]
                have hQBb : ∀ b, |QB b| ≤ rBmax / (1 - γ) := by
                  obtain ⟨i0, hi0⟩ := Finite.exists_max (fun b => |QB b|)
                  have hs : |∑ j, PπB i0 j * QB j| ≤ |QB i0| := by
                    calc _ ≤ ∑ j, |PπB i0 j * QB j| := Finset.abs_sum_le_sum_abs _ _
                      _ = ∑ j, PπB i0 j * |QB j| := by
                          apply Finset.sum_congr rfl; intro j _; rw [abs_mul, abs_of_nonneg (PπB_nn i0 j)]
                      _ ≤ ∑ j, PπB i0 j * |QB i0| :=
                          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hi0 j) (PπB_nn i0 j))
                      _ = |QB i0| := by rw [← Finset.sum_mul, PπB_sum i0, one_mul]
                  have h1 : |QB i0| ≤ rBmax + γ * |QB i0| := by
                    calc |QB i0| = |rB i0 + γ * ∑ j, PπB i0 j * QB j| := by rw [← hQB i0]
                      _ ≤ |rB i0| + |γ * ∑ j, PπB i0 j * QB j| := abs_add_le _ _
                      _ = |rB i0| + γ * |∑ j, PπB i0 j * QB j| := by rw [abs_mul, abs_of_nonneg hγ]
                      _ ≤ rBmax + γ * |QB i0| := by gcongr; exact hrB i0
                  intro b
                  rw [le_div_iff₀ h1γ]
                  nlinarith [mul_le_mul_of_nonneg_right (hi0 b) h1γ.le]
                have hRA : 0 ≤ rAmax / (1 - γ) := div_nonneg hrA0 h1γ.le
                have hRB : 0 ≤ rBmax / (1 - γ) := div_nonneg hrB0 h1γ.le
                obtain ⟨D, hD⟩ : ∃ D : XA × XB → ℝ, D = fun q => QAB q - (QA q.1 + QB q.2) := ⟨_, rfl⟩
                obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 * γ * (rAmax + rBmax) / (1 - γ) ^ 2 := ⟨_, rfl⟩
                have hc0 : 0 ≤ c := by rw [hc]; positivity
                have mainB : ∀ d ∈ {d : ℝ | ∃ Q : Matrix (XA × XB) (XA × XB) ℝ,
                    IsSeparable Q ∧ IsTransitionMatrix Q ∧ d = tvDist P Q}, |D p| ≤ c * d := by
                  rintro d ⟨Q', ⟨K, x, PAj, PBj, hW⟩, hQ', rfl⟩
                  have hW' : IsSeparableWitness Q' K x PAj PBj := hW
                  have hdiffA : ∀ a b, ∑ a', |∑ b', P (a,b) (a',b') - PπA a a'| ≤ 4 * tvDist P Q' := by
                    intro a b
                    have h1 := margA Q' a b
                    have h2 := locA Q' K x PAj PBj hW' a
                    simp only [witA Q' K x PAj PBj hW' a b] at h1
                    calc _ ≤ ∑ a', (|∑ b', P (a,b) (a',b') - ∑ k, x k * PAj k a a'| +
                            |PπA a a' - ∑ k, x k * PAj k a a'|) := by
                          apply Finset.sum_le_sum; intro a' _
                          have := abs_sub_le (∑ b', P (a,b) (a',b')) (∑ k, x k * PAj k a a') (PπA a a')
                          rw [abs_sub_comm (∑ k, x k * PAj k a a') (PπA a a')] at this; exact this
                      _ = _ := Finset.sum_add_distrib
                      _ ≤ _ := by linarith
                  have hdiffB : ∀ a b, ∑ b', |∑ a', P (a,b) (a',b') - PπB b b'| ≤ 4 * tvDist P Q' := by
                    intro a b
                    have h1 := margB Q' a b
                    have h2 := locB Q' K x PAj PBj hW' b
                    simp only [witB Q' K x PAj PBj hW' a b] at h1
                    calc _ ≤ ∑ b', (|∑ a', P (a,b) (a',b') - ∑ k, x k * PBj k b b'| +
                            |PπB b b' - ∑ k, x k * PBj k b b'|) := by
                          apply Finset.sum_le_sum; intro b' _
                          have := abs_sub_le (∑ a', P (a,b) (a',b')) (∑ k, x k * PBj k b b') (PπB b b')
                          rw [abs_sub_comm (∑ k, x k * PBj k b b') (PπB b b')] at this; exact this
                      _ = _ := Finset.sum_add_distrib
                      _ ≤ _ := by linarith
                  have errA : ∀ a b, |∑ a', (∑ b', P (a,b) (a',b') - PπA a a') * QA a'| ≤
                      4 * tvDist P Q' * (rAmax / (1 - γ)) := by
                    intro a b
                    calc _ ≤ ∑ a', |(∑ b', P (a,b) (a',b') - PπA a a') * QA a'| :=
                          Finset.abs_sum_le_sum_abs _ _
                      _ = ∑ a', |∑ b', P (a,b) (a',b') - PπA a a'| * |QA a'| := by simp only [abs_mul]
                      _ ≤ ∑ a', |∑ b', P (a,b) (a',b') - PπA a a'| * (rAmax / (1 - γ)) :=
                          Finset.sum_le_sum (fun a' _ => mul_le_mul_of_nonneg_left (hQAb a') (abs_nonneg _))
                      _ = (∑ a', |∑ b', P (a,b) (a',b') - PπA a a'|) * (rAmax / (1 - γ)) := by
                          rw [Finset.sum_mul]
                      _ ≤ _ := mul_le_mul_of_nonneg_right (hdiffA a b) hRA
                  have errB : ∀ a b, |∑ b', (∑ a', P (a,b) (a',b') - PπB b b') * QB b'| ≤
                      4 * tvDist P Q' * (rBmax / (1 - γ)) := by
                    intro a b
                    calc _ ≤ ∑ b', |(∑ a', P (a,b) (a',b') - PπB b b') * QB b'| :=
                          Finset.abs_sum_le_sum_abs _ _
                      _ = ∑ b', |∑ a', P (a,b) (a',b') - PπB b b'| * |QB b'| := by simp only [abs_mul]
                      _ ≤ ∑ b', |∑ a', P (a,b) (a',b') - PπB b b'| * (rBmax / (1 - γ)) :=
                          Finset.sum_le_sum (fun b' _ => mul_le_mul_of_nonneg_left (hQBb b') (abs_nonneg _))
                      _ = (∑ b', |∑ a', P (a,b) (a',b') - PπB b b'|) * (rBmax / (1 - γ)) := by
                          rw [Finset.sum_mul]
                      _ ≤ _ := mul_le_mul_of_nonneg_right (hdiffB a b) hRB
                  have iden : ∀ a b, D (a,b) = γ * ∑ q, P (a,b) q * D q +
                      γ * (∑ a', (∑ b', P (a,b) (a',b') - PπA a a') * QA a' +
                        ∑ b', (∑ a', P (a,b) (a',b') - PπB b b') * QB b') := by
                    intro a b
                    have e1 : ∑ q, P (a,b) q * (QA q.1 + QB q.2) =
                        ∑ a', (∑ b', P (a,b) (a',b')) * QA a' + ∑ b', (∑ a', P (a,b) (a',b')) * QB b' := by
                      simp only [mul_add, Finset.sum_add_distrib]
                      congr 1
                      · rw [Fintype.sum_prod_type]; simp only [Finset.sum_mul]
                      · rw [Fintype.sum_prod_type_right]; simp only [Finset.sum_mul]
                    have e2 : ∑ q, P (a,b) q * D q =
                        ∑ q, P (a,b) q * QAB q - ∑ q, P (a,b) q * (QA q.1 + QB q.2) := by
                      rw [hD, ← Finset.sum_sub_distrib]; simp only [mul_sub]
                    have e3 : ∑ a', (∑ b', P (a,b) (a',b') - PπA a a') * QA a' =
                        ∑ a', (∑ b', P (a,b) (a',b')) * QA a' - ∑ a', PπA a a' * QA a' := by
                      rw [← Finset.sum_sub_distrib]; simp only [sub_mul]
                    have e4 : ∑ b', (∑ a', P (a,b) (a',b') - PπB b b') * QB b' =
                        ∑ b', (∑ a', P (a,b) (a',b')) * QB b' - ∑ b', PπB b b' * QB b' := by
                      rw [← Finset.sum_sub_distrib]; simp only [sub_mul]
                    have h1 := hQAB (a,b)
                    have h2 := hQA a
                    have h3 := hQB b
                    dsimp only at h1
                    rw [e2, e1, e3, e4]
                    have hDab : D (a,b) = QAB (a,b) - (QA a + QB b) := by rw [hD]
                    rw [hDab]
                    linear_combination h1 - h2 - h3
                  have hbound : ∀ q : XA × XB, |D q| ≤
                      γ * (4 * tvDist P Q' * (rAmax / (1 - γ)) + 4 * tvDist P Q' * (rBmax / (1 - γ))) +
                      γ * ∑ q', P q q' * |D q'| := by
                    rintro ⟨a, b⟩
                    rw [iden a b]
                    calc _ ≤ |γ * ∑ q, P (a,b) q * D q| + |γ * (∑ a', (∑ b', P (a,b) (a',b') - PπA a a') * QA a' +
                        ∑ b', (∑ a', P (a,b) (a',b') - PπB b b') * QB b')| := abs_add_le _ _
                      _ = γ * |∑ q, P (a,b) q * D q| + γ * |∑ a', (∑ b', P (a,b) (a',b') - PπA a a') * QA a' +
                        ∑ b', (∑ a', P (a,b) (a',b') - PπB b b') * QB b'| := by
                          rw [abs_mul, abs_mul, abs_of_nonneg hγ]
                      _ ≤ γ * ∑ q, P (a,b) q * |D q| +
                          γ * (4 * tvDist P Q' * (rAmax / (1 - γ)) + 4 * tvDist P Q' * (rBmax / (1 - γ))) := by
                          gcongr
                          · calc _ ≤ ∑ q, |P (a,b) q * D q| := Finset.abs_sum_le_sum_abs _ _
                              _ = _ := by
                                apply Finset.sum_congr rfl; intro q _
                                rw [abs_mul, abs_of_nonneg (hP.1 _ _)]
                          · exact (abs_add_le _ _).trans (add_le_add (errA a b) (errB a b))
                      _ = _ := by ring
                  obtain ⟨q0, hq0⟩ := Finite.exists_max (fun q => |D q|)
                  have hs : ∑ q', P q0 q' * |D q'| ≤ |D q0| := by
                    calc _ ≤ ∑ q', P q0 q' * |D q0| :=
                          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hq0 j) (hP.1 q0 j))
                      _ = |D q0| := by rw [← Finset.sum_mul, hP.2 q0, one_mul]
                  have hb0 := hbound q0
                  have hE0 : c * tvDist P Q' = γ * (4 * tvDist P Q' * (rAmax / (1 - γ)) +
                      4 * tvDist P Q' * (rBmax / (1 - γ))) / (1 - γ) := by
                    rw [hc]; field_simp
                  rw [hE0, le_div_iff₀ h1γ]
                  have hγD : γ * ∑ q', P q0 q' * |D q'| ≤ γ * |D q0| := mul_le_mul_of_nonneg_left hs hγ
                  nlinarith [mul_le_mul_of_nonneg_right (hq0 p) h1γ.le]
                have hS : ({d : ℝ | ∃ Q : Matrix (XA × XB) (XA × XB) ℝ,
                    IsSeparable Q ∧ IsTransitionMatrix Q ∧ d = tvDist P Q} : Set ℝ).Nonempty := by
                  have hIA : IsTransitionMatrix (1 : Matrix XA XA ℝ) :=
                    ⟨fun i j => by rw [Matrix.one_apply]; split_ifs <;> norm_num,
                     fun i => by simp [Matrix.one_apply]⟩
                  have hIB : IsTransitionMatrix (1 : Matrix XB XB ℝ) :=
                    ⟨fun i j => by rw [Matrix.one_apply]; split_ifs <;> norm_num,
                     fun i => by simp [Matrix.one_apply]⟩
                  refine ⟨tvDist P (tensorProd (1 : Matrix XA XA ℝ) (1 : Matrix XB XB ℝ)), _, ?_, ?_, rfl⟩
                  · refine ⟨1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => hIA, fun _ => hIB, ?_, ?_⟩
                    · simp
                    · simp
                  · refine ⟨fun i j => mul_nonneg (hIA.1 _ _) (hIB.1 _ _), fun i => ?_⟩
                    rw [Fintype.sum_prod_type]
                    simp [tensorProd, Matrix.one_apply]
                have hfin : |D p| ≤ c * tvEntanglement P := by
                  rcases hc0.eq_or_lt with h | h
                  · obtain ⟨d, hd⟩ := hS
                    have := mainB d hd
                    rw [← h] at this ⊢
                    simpa using this
                  · have : |D p| / c ≤ tvEntanglement P := by
                      unfold tvEntanglement
                      exact le_csInf hS (fun d hd => by rw [div_le_iff₀ h]; linarith [mainB d hd])
                    rw [div_le_iff₀ h] at this; linarith
                have hDp : D p = QAB p - (QA p.1 + QB p.2) := by rw [hD]
                rw [← hDp]
                calc _ ≤ c * tvEntanglement P := hfin
                  _ = _ := by rw [hc]; ring
