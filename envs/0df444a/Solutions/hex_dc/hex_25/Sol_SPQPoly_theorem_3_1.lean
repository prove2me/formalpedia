-- Prove2me | solution 1 for SPQPoly.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T09:31:57.996977+00:00
-- url     : https://prove2.me/submissions/49c7ed22-5c64-4012-9528-9b527a84570f

import Definitions.hex_90.hex_55.Def_SPQPoly_NSPQ
import Definitions.hex_d9.hex_47.Def_SPQPoly_SigmaSPQ
import Theorems.hex_70.hex_4d.Thm_SPQPoly_theorem_3_4
import Theorems.hex_fb.hex_69.Thm_SemialgebraicSDP_Copositive_Supplement_theorem_3_2

open MvPolynomial SPQPoly
open SemialgebraicSDP.Copositive.Supplement

private abbrev RealMvPoly (n : ℕ) := MvPolynomial (Fin n) ℝ

-- The new first variable fills each monomial out to the same degree.
private noncomputable def liftExp {n : ℕ} (d : ℕ) (e : Fin n →₀ ℕ) : Fin (n+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons (d - e.degree) (fun i => e i))

private noncomputable def liftForm {n : ℕ} (d : ℕ) (p : RealMvPoly n) : RealMvPoly (n+1) :=
  ∑ e ∈ p.support, monomial (liftExp d e) (coeff e p)

private theorem lift_homogeneous {n d : ℕ} (p : RealMvPoly n) (hd : p.totalDegree ≤ d) :
    (liftForm d p).IsHomogeneous d := by
  classical
  change (∑ e ∈ p.support, monomial (liftExp d e) (coeff e p)) ∈ homogeneousSubmodule (Fin (n+1)) ℝ d
  apply Submodule.sum_mem
  intro e he
  apply isHomogeneous_monomial
  have hle : e.degree ≤ d := (le_totalDegree he).trans hd
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  change d - e.degree + ∑ i, e i = d
  rw [← Finsupp.degree_eq_sum, Nat.sub_add_cancel hle]

private theorem eval_lift {n : ℕ} (p : RealMvPoly n) (d : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    eval (Fin.cons t x) (liftForm d p) =
      ∑ e ∈ p.support, coeff e p * (t^(d-e.degree) * ∏ i, (x i)^(e i)) := by
  classical
  rw [liftForm, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  rfl

private theorem eval_lift_scaled {n d : ℕ} (p : RealMvPoly n) (hd : p.totalDegree ≤ d)
    (t : ℝ) (x : Fin n → ℝ) :
    eval (Fin.cons t (fun i => t * x i)) (liftForm d p) = t^d * eval x p := by
  classical
  rw [eval_lift, eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  have hle : e.degree ≤ d := (le_totalDegree he).trans hd
  calc
    _ = t^(d - e.degree + e.degree) * (coeff e p * ∏ i, (x i)^(e i)) := by rw [pow_add]; ring
    _ = _ := by rw [Nat.sub_add_cancel hle]

private theorem lift_nonnegative {n d : ℕ} (p : RealMvPoly n) (hd : p.totalDegree ≤ d)
    (even : Even d) (hp : ∀ x, 0 ≤ eval x p) (v : Fin (n+1) → ℝ) :
    0 ≤ eval v (liftForm d p) := by
  let x := Fin.tail v
  let f (t : ℝ) := eval (Fin.cons t x) (liftForm d p)
  have hc : Continuous f := by
    apply (liftForm d p).continuous_eval.comp
    apply continuous_pi
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact continuous_id
    · exact continuous_const
  have h (t : ℝ) (ht : t ≠ 0) : 0 ≤ f t := by
    let y (i : Fin n) := x i / t
    have hxy : (fun i => t * y i) = x := by funext i; dsimp [y]; field_simp
    have he := eval_lift_scaled p hd t y
    rw [hxy] at he
    change 0 ≤ eval (Fin.cons t x) (liftForm d p)
    rw [he]
    exact mul_nonneg (even.pow_nonneg t) (hp y)
  have hall : ∀ t, 0 ≤ f t := (dense_compl_singleton (0 : ℝ)).induction
    (fun t ht => h t ht) (isClosed_le continuous_const hc)
  simpa only [f, x, Fin.cons_self_tail] using hall (v 0)

-- Setting the homogenizing variable equal to one takes a sum of squares
-- of forms to a sum of squares of ordinary polynomials.
private theorem affine_sos {n d : ℕ} (casesH : n = 1 ∨ d = 2 ∨ (n = 2 ∧ d = 4))
    (even : Even d) (p : RealMvPoly n) (hd : p.totalDegree ≤ d) (hp : ∀ x, 0 ≤ eval x p) :
    IsSumSq p := by
  classical
  obtain ⟨k, hk⟩ := even
  have hdk : d = 2*k := by omega
  have hforms := ((SemialgebraicSDP.Copositive.Supplement.theorem_3_2 (n+1) k).2).2 (by omega)
  have hnon : liftForm d p ∈ nonnegativeForms (n+1) (2*k) := by
    rw [← hdk]
    exact ⟨lift_homogeneous p hd, lift_nonnegative p hd ⟨k, hk⟩ hp⟩
  rw [← hforms] at hnon
  obtain ⟨m, q, _, hq⟩ := hnon
  let coords : Fin (n+1) → RealMvPoly n := Fin.cons 1 X
  let substOne : RealMvPoly (n+1) →ₐ[ℝ] RealMvPoly n := aeval coords
  have recover : substOne (liftForm d p) = p := by
    apply MvPolynomial.funext
    intro x
    change (aeval x) (aeval coords (liftForm d p)) = eval x p
    rw [comp_aeval_apply]
    have hsub : (fun i => (aeval x) (coords i)) = Fin.cons 1 x := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [coords]
    rw [hsub, aeval_eq_eval]
    simpa only [one_mul, one_pow] using eval_lift_scaled p hd 1 x
  rw [← recover, hq, map_sum]
  simpa only [map_pow] using IsSumSq.sum_sq Finset.univ (fun i => substOne (q i))

private theorem nonnegative_of_sos {n : ℕ} {p : RealMvPoly n} (h : IsSumSq p) (x : Fin n → ℝ) :
    0 ≤ eval x p := by
  induction h with
  | zero => simp
  | sq_add a _ ih => simpa only [map_add, map_mul] using add_nonneg (mul_self_nonneg (eval x a)) ih

theorem solution (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (hev : Even d) :
    (SigmaSPQ n d = NSPQ n d ↔ (n = 1 ∨ d = 2 ∨ (n = 2 ∧ d = 4))) ∧
    (SigmaSPQle n d = NSPQle n d ↔ (n = 1 ∨ d = 2 ∨ (n = 2 ∧ d = 4))) := by
  by_cases h : n = 1 ∨ d = 2 ∨ (n = 2 ∧ d = 4)
  · refine ⟨⟨fun _ => h, fun _ => Set.Subset.antisymm ?_ ?_⟩,
        ⟨fun _ => h, fun _ => Set.Subset.antisymm ?_ ?_⟩⟩
    · intro p hp; exact ⟨hp.1, hp.2.1, nonnegative_of_sos hp.2.2⟩
    · intro p hp; exact ⟨hp.1, hp.2.1, affine_sos h hev p hp.2.1.le hp.2.2⟩
    · intro p hp; exact ⟨hp.1, hp.2.1, nonnegative_of_sos hp.2.2⟩
    · intro p hp; exact ⟨hp.1, hp.2.1, affine_sos h hev p hp.2.1 hp.2.2⟩
  · have bad : (2 ≤ n ∧ 6 ≤ d) ∨ (3 ≤ n ∧ 4 ≤ d) := by
      obtain ⟨k, hk⟩ := hev
      omega
    obtain ⟨hexact, hle⟩ := SPQPoly.theorem_3_4 n d bad
    obtain ⟨p, hp, hps⟩ := hexact hev
    obtain ⟨q, hq, hqs⟩ := hle
    exact ⟨⟨fun eq => (hps (eq.symm ▸ hp)).elim, fun hg => (h hg).elim⟩,
      ⟨fun eq => (hqs (eq.symm ▸ hq)).elim, fun hg => (h hg).elim⟩⟩
