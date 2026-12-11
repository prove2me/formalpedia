-- Prove2me | solution 1 for LeeHildebrand2026.pricing_infeasible_iff
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:29:53.458124+00:00
-- url     : https://prove2.me/submissions/e45d8baa-41f8-48fa-af74-e87d9e52f478

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib

open Finset LeeHildebrand2026

namespace LeeHildebrand2026.PricingAux

/-- A pure strategy, seen as a mixed strategy. -/
theorem mixed_single {a : ℕ} (k : Fin a) : IsMixed (Pi.single k (1 : ℝ)) := by
  refine ⟨fun i => ?_, ?_⟩
  · by_cases h : i = k
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp

/-- A strategy that is a best response to some belief is not strictly dominated. -/
theorem not_dominated_of_best {a b : ℕ} (M : Fin a → Fin b → ℝ) (μ : Fin b → ℝ)
    (hμ : IsMixed μ) (x : Fin a) (hx : ∀ k, rowPay M k μ ≤ rowPay M x μ) :
    ¬ StrictlyDominated M x := by
  rintro ⟨σ, hσ, hdom⟩
  have hpos : ∃ j, 0 < μ j := by
    by_contra h
    push Not at h
    have h' : ∑ j, μ j ≤ 0 := Finset.sum_nonpos (fun j _ => h j)
    linarith [hμ.2]
  have h1 : rowPay M x μ < ∑ j, μ j * ∑ k, σ k * M k j := by
    unfold rowPay
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (hdom j).le (hμ.1 j)
    · obtain ⟨j, hj⟩ := hpos
      exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_left (hdom j) hj⟩
  have h2 : ∑ j, μ j * ∑ k, σ k * M k j = ∑ k, σ k * rowPay M k μ := by
    unfold rowPay
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ k, σ k * rowPay M k μ ≤ ∑ k, σ k * rowPay M x μ :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hx k) (hσ.1 k)
  rw [← Finset.sum_mul, hσ.2, one_mul] at h3
  linarith

/-- Pearce's lemma: a strategy that is not strictly dominated by a mixed strategy is a best
response to some belief. -/
theorem best_of_not_dominated {a b : ℕ} (M : Fin a → Fin b → ℝ) (x : Fin a)
    (hx : ¬ StrictlyDominated M x) :
    ∃ μ : Fin b → ℝ, IsMixed μ ∧ ∀ k, rowPay M k μ ≤ rowPay M x μ := by
  classical
  -- the open positive orthant and the set of achievable payoff gains over `x`
  let P : Set (Fin b → ℝ) := Set.univ.pi (fun _ => Set.Ioi (0 : ℝ))
  let D : Set (Fin b → ℝ) :=
    {d | ∃ σ : Fin a → ℝ, IsMixed σ ∧ ∀ j, d j = ∑ k, σ k * M k j - M x j}
  have hPo : IsOpen P := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)
  have hPc : Convex ℝ P := convex_pi (fun _ _ => convex_Ioi 0)
  have hDc : Convex ℝ D := by
    rintro d1 ⟨σ1, h1, e1⟩ d2 ⟨σ2, h2, e2⟩ s t hs ht hst
    refine ⟨s • σ1 + t • σ2, ⟨fun k => ?_, ?_⟩, fun j => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs (h1.1 k)) (mul_nonneg ht (h2.1 k))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h1.2, h2.2]
      linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1 j, e2 j, add_mul,
        Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      linear_combination (-(M x j)) * hst
  have hdisj : Disjoint P D := by
    rw [Set.disjoint_left]
    rintro p hp ⟨σ, hσ, e⟩
    refine hx ⟨σ, hσ, fun j => ?_⟩
    have hj : 0 < p j := hp j (Set.mem_univ j)
    rw [e j] at hj
    linarith
  obtain ⟨f, u, hfP, hfD⟩ := geometric_hahn_banach_open hPc hPo hDc hdisj
  -- the pure strategies give points of `D`
  have hpure : ∀ k, (fun j => M k j - M x j) ∈ D := fun k =>
    ⟨Pi.single k 1, mixed_single k, fun j => by simp [Pi.single_apply]⟩
  -- coordinates of the separating functional
  let c : Fin b → ℝ := fun j => f (Pi.single j 1)
  have hf : ∀ v : Fin b → ℝ, f v = ∑ j, v j * c j := by
    intro v
    have h := LinearMap.pi_apply_eq_sum_univ (f : (Fin b → ℝ) →ₗ[ℝ] ℝ) v
    simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    show v j * f (fun i => if j = i then 1 else 0) = v j * f (Pi.single j 1)
    congr 2
    ext i
    simp [Pi.single_apply, eq_comm]
  have hu0 : u ≤ 0 := by
    have h := hfD _ (hpure x)
    rw [hf] at h
    simpa using h
  have hones : ∀ ε : ℝ, 0 < ε → ε * ∑ j, c j < u := by
    intro ε hε
    have h := hfP (fun _ => ε) (fun j _ => hε)
    rw [hf] at h
    simpa [Finset.mul_sum] using h
  have hN : ∑ j, c j < 0 := by
    have h := hones 1 one_pos
    linarith
  have hu : u = 0 := by
    by_contra hne
    have hu' : u < 0 := lt_of_le_of_ne hu0 hne
    have h := hones (u / (2 * ∑ j, c j)) (div_pos_of_neg_of_neg hu' (by linarith))
    have e : u / (2 * ∑ j, c j) * ∑ j, c j = u / 2 := by
      field_simp [hN.ne]
    rw [e] at h
    linarith
  have hcj : ∀ j, c j ≤ 0 := by
    intro j
    by_contra h
    push Not at h
    have hεpos : 0 < c j / (-(∑ i, c i)) := div_pos h (by linarith)
    have h' := hfP (fun i => (if i = j then 1 else 0) + c j / (-(∑ i, c i)))
      (fun i _ => by
        show (0 : ℝ) < (if i = j then 1 else 0) + c j / (-(∑ i, c i))
        split_ifs <;> linarith)
    rw [hf, hu] at h'
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, ← Finset.mul_sum] at h'
    have e : c j / (-(∑ i, c i)) * ∑ i, c i = - c j := by
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hN.ne]
    rw [e] at h'
    linarith
  refine ⟨fun j => c j / ∑ i, c i, ⟨fun j => div_nonneg_of_nonpos (hcj j) hN.le, ?_⟩, fun k => ?_⟩
  · rw [← Finset.sum_div, div_self hN.ne]
  · have h := hfD _ (hpure k)
    rw [hf, hu] at h
    unfold rowPay
    have e : ∑ j, c j / (∑ i, c i) * M x j - ∑ j, c j / (∑ i, c i) * M k j
        = (-(1 / ∑ i, c i)) * ∑ j, (M k j - M x j) * c j := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hN.ne]
      ring
    have hnn : 0 ≤ (-(1 / ∑ i, c i)) * ∑ j, (M k j - M x j) * c j :=
      mul_nonneg (by rw [neg_nonneg]; exact (one_div_neg.2 hN).le) h
    linarith

end LeeHildebrand2026.PricingAux

open LeeHildebrand2026.PricingAux

theorem solution {a b : ℕ} (M : Fin a → Fin b → ℝ) (S : Finset (Fin a)) :
    ¬ PricingFeasible M S ↔ ∀ x, ¬ StrictlyDominated M x → x ∈ S := by
  constructor
  · intro h x hx
    by_contra hxS
    obtain ⟨μ, hμ, hbest⟩ := best_of_not_dominated M x hx
    exact h ⟨x, hxS, μ, hμ, fun s _ => hbest s⟩
  · rintro h ⟨x, hxS, μ, hμ, hS⟩
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => rowPay M k μ)
      ⟨x, Finset.mem_univ x⟩
    have hkS : k ∈ S :=
      h k (not_dominated_of_best M μ hμ k (fun k' => hk k' (Finset.mem_univ _)))
    have hxk : rowPay M k μ ≤ rowPay M x μ := hS k hkS
    exact hxS (h x (not_dominated_of_best M μ hμ x
      (fun k' => (hk k' (Finset.mem_univ _)).trans hxk)))
