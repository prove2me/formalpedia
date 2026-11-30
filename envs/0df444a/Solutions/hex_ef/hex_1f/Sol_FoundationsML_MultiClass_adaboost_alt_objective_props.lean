-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_alt_objective_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:00:49.723779+00:00
-- url     : https://prove2.me/submissions/4ba989d0-8e54-4748-b4ea-56b3da824c2e

import Mathlib

theorem solution {X : Type*} (k m N : ℕ) (hk : 1 ≤ k) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ) :
    ConvexOn ℝ Set.univ (fun α : Fin N → ℝ => ∑ i,
      Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) *
        ∑ j, α j * h j (S i, l)))) ∧
    (∀ α : Fin N → ℝ, ∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) *
        ∑ j, α j * h j (S i, l))) ≤
      (1 / (k : ℝ)) * ∑ i, ∑ l,
        Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) ∧
    (∀ α : Fin N → ℝ, (∑ i, (if ∑ l, (if y i l then (1 : ℝ) else -1) *
        ∑ j, α j * h j (S i, l) ≤ 0 then (1 : ℝ) else 0)) ≤
      ∑ i, Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) *
        ∑ j, α j * h j (S i, l)))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set L : Fin m → (Fin N → ℝ) →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun α => -((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) *
        ∑ j, α j * h j (S i, l))
      map_add' := by
        intro a b
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]; ring
      map_smul' := by
        intro c a
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg,
          Finset.sum_neg_distrib, neg_inj]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
        ring } with hL
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun α : Fin N → ℝ => ∑ i,
        Real.exp (-((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) *
          ∑ j, α j * h j (S i, l)))) = fun α => ∑ i, Real.exp (L i α) := rfl
    rw [hfun]
    have hc : ∀ i, ConvexOn ℝ Set.univ (fun α : Fin N → ℝ => Real.exp (L i α)) := by
      intro i
      have := convexOn_exp.comp_linearMap (L i)
      rw [Set.preimage_univ] at this
      exact this
    have hsum : ∀ (T : Finset (Fin m)),
        ConvexOn ℝ Set.univ (fun α : Fin N → ℝ => ∑ i ∈ T, Real.exp (L i α)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) convex_univ
      | insert a T ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hc a).add ih
    exact hsum Finset.univ
  · intro α
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    set v : Fin k → ℝ := fun l => -((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))
      with hv
    have hJ := (convexOn_exp).map_sum_le (t := Finset.univ) (w := fun _ : Fin k => 1 / (k : ℝ))
      (p := v) (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hJ
    have e1 : -((1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)) =
        ∑ l, 1 / (k : ℝ) * v l := by
      simp only [hv, mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [e1]
    refine hJ.trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
  · intro α
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hu : ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l) ≤ 0
    · rw [if_pos hu]
      apply Real.one_le_exp
      have : (1 / (k : ℝ)) * ∑ l, (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hu
      linarith
    · rw [if_neg hu]; exact (Real.exp_pos _).le
