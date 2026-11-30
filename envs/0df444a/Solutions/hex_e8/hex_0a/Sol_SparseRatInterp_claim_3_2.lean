-- Prove2me | solution 1 for SparseRatInterp.claim_3_2
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:56:56.345454+00:00
-- url     : https://prove2.me/submissions/e1c3ed99-3d59-4185-acb9-c694407bc3d7

import Definitions.hex_b5.hex_8c.Def_SparseLowFactors_BoundedDeg_Normalization
import Definitions.hex_75.hex_9d.Def_SparseLowFactors_BoundedDeg_Sparse
import Definitions.hex_99.hex_87.Def_SparseRatInterp_Classes
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open MvPolynomial SparseLowFactors.BoundedDeg
namespace SparseRatInterp

theorem _root_.solution {K : Type} [Field K] (N δ : ℕ) (f : Fin N → Polynomial K)
    (hgcd : ∀ c : Polynomial K, (∀ j, c ∣ f j) → IsUnit c)
    (hδ : δ = Finset.univ.sup fun j => (f j).natDegree) (hδ1 : 1 ≤ δ) :
    (Matrix.of fun (r : Fin (2 * δ)) (c : Fin N × Fin δ) =>
        (Polynomial.X ^ (c.2 : ℕ) * f c.1).coeff r).rank = 2 * δ  := by
  classical
  set M := (Matrix.of fun (r : Fin (2 * δ)) (c : Fin N × Fin δ) => (Polynomial.X ^ (c.2 : ℕ) * f c.1).coeff r) with hM
  -- a member of maximal degree
  have Npos : 0 < N := by
    by_contra h
    have : N = 0 := by omega
    subst this
    rw [Finset.univ_eq_empty, Finset.sup_empty] at hδ
    simp at hδ; omega
  obtain ⟨j0, _, hj0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin N)) ⟨⟨0, Npos⟩, Finset.mem_univ _⟩ (fun j => (f j).natDegree)
  have degg : (f j0).natDegree = δ := by rw [hδ]; exact hj0.symm
  set g := f j0 with hg
  have g0 : g ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at degg; omega
  have degle : ∀ j, (f j).natDegree ≤ δ := fun j => by
    rw [hδ]; exact Finset.le_sup (f := fun j => (f j).natDegree) (Finset.mem_univ j)
  -- Bezout
  have bez : ∃ a : Fin N → Polynomial K, ∑ j, a j * f j = 1 := by
    set I : Ideal (Polynomial K) := Ideal.span (Set.range f) with hI
    obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
    have du : IsUnit d := by
      refine hgcd d (fun j => ?_)
      have : f j ∈ I := Ideal.subset_span ⟨j, rfl⟩
      rw [hd] at this
      exact Ideal.mem_span_singleton.1 this
    have one : (1 : Polynomial K) ∈ I := by
      have : I = ⊤ := by
        rw [hd]; exact Ideal.span_singleton_eq_top.2 du
      rw [this]; exact Submodule.mem_top
    exact Ideal.mem_span_range_iff_exists_fun.1 one
  obtain ⟨a, ha⟩ := bez
  have surj : ∀ h : Polynomial K, h.degree < ((2*δ : ℕ) : WithBot ℕ) →
      ∃ b : Fin N → Polynomial K, (∀ j, (b j).degree < (δ : WithBot ℕ)) ∧ ∑ j, b j * f j = h := by
    intro h hh
    set r : Fin N → Polynomial K := fun j => (h * a j) % g with hr
    set q : Fin N → Polynomial K := fun j => (h * a j) / g with hq
    have gdeg : g.degree = (δ : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree g0, degg]
    have rdeg : ∀ j, (r j).degree < (δ : WithBot ℕ) := fun j => by
      rw [← gdeg]; exact Polynomial.degree_mod_lt _ g0
    set r' : Fin N → Polynomial K := Function.update r j0 0 with hr'
    set T := ∑ j, r' j * f j with hT
    set Q := (∑ j, q j * f j) + r j0 with hQ
    have id : h = Q * g + T := by
      have e1 : h = ∑ j, (h * a j) * f j := by
        conv_lhs => rw [← mul_one h, ← ha, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have e2 : ∀ j, (h * a j) * f j = (q j * f j) * g + r j * f j := by
        intro j
        have := EuclideanDomain.div_add_mod (h * a j) g
        conv_lhs => rw [← this]
        simp only [hq, hr]; ring
      have e3 : ∑ j, r j * f j = T + r j0 * g := by
        rw [hT, ← Finset.sum_erase_add _ _ (Finset.mem_univ j0), ← Finset.sum_erase_add _ (fun j => r' j * f j) (Finset.mem_univ j0)]
        have : ∑ x ∈ Finset.univ.erase j0, r x * f x = ∑ x ∈ Finset.univ.erase j0, r' x * f x :=
          Finset.sum_congr rfl (fun x hx => by rw [hr', Function.update_of_ne (Finset.ne_of_mem_erase hx)])
        rw [this, hr', Function.update_self, zero_mul, add_zero]
      conv_lhs => rw [e1, Finset.sum_congr rfl (fun j _ => e2 j), Finset.sum_add_distrib, ← Finset.sum_mul, e3]
      rw [hQ]; ring
    have r'deg : ∀ j, (r' j).degree < (δ : WithBot ℕ) := by
      intro j
      by_cases hj : j = j0
      · rw [hr', hj, Function.update_self, Polynomial.degree_zero]; exact WithBot.bot_lt_coe δ
      · rw [hr', Function.update_of_ne hj]; exact rdeg j
    have Tdeg : T.degree < ((2*δ : ℕ) : WithBot ℕ) := by
      rw [hT]
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 (fun j _ => ?_))
      rcases eq_or_ne (r' j) 0 with h0 | h0
      · rw [h0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      have h1 : (r' j).natDegree < δ := (Polynomial.natDegree_lt_iff_degree_lt h0).2 (r'deg j)
      have h2 : (r' j * f j).natDegree < 2*δ := by
        have := (Polynomial.natDegree_mul_le (p := r' j) (q := f j))
        have := degle j
        omega
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.2 h2)
    have Qdeg : Q.degree < (δ : WithBot ℕ) := by
      rcases eq_or_ne Q 0 with h0 | h0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      have prod : (Q * g).degree < ((2*δ : ℕ) : WithBot ℕ) := by
        have : Q * g = h - T := by rw [id]; ring
        rw [this]
        exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hh Tdeg)
      have nd : (Q * g).natDegree < 2*δ := (Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero h0 g0)).2 prod
      rw [Polynomial.natDegree_mul h0 g0, degg] at nd
      exact (Polynomial.natDegree_lt_iff_degree_lt h0).1 (by omega)
    refine ⟨Function.update r' j0 Q, fun j => ?_, ?_⟩
    · by_cases hj : j = j0
      · rw [hj, Function.update_self]; exact Qdeg
      · rw [Function.update_of_ne hj]; exact r'deg j
    · have : ∑ j, Function.update r' j0 Q j * f j = T + Q * g := by
        rw [hT, ← Finset.sum_erase_add _ _ (Finset.mem_univ j0), ← Finset.sum_erase_add _ (fun j => r' j * f j) (Finset.mem_univ j0)]
        have : ∑ x ∈ Finset.univ.erase j0, Function.update r' j0 Q x * f x = ∑ x ∈ Finset.univ.erase j0, r' x * f x :=
          Finset.sum_congr rfl (fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)])
        rw [this, Function.update_self, hr', Function.update_self, zero_mul, add_zero]
      rw [this, id, add_comm]
  have range : LinearMap.range M.mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro v _
    set h : Polynomial K := ∑ i : Fin (2*δ), Polynomial.monomial (i:ℕ) (v i) with hh
    have hdeg : h.degree < ((2*δ : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 (fun i _ => ?_))
      exact lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) (WithBot.coe_lt_coe.2 i.2)
    obtain ⟨b, bd, bs⟩ := surj h hdeg
    refine ⟨fun c => (b c.1).coeff c.2, ?_⟩
    funext i
    have expand : ∀ j, b j = ∑ k : Fin δ, Polynomial.C ((b j).coeff k) * Polynomial.X ^ (k:ℕ) := by
      intro j
      rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C ((b j).coeff k) * Polynomial.X ^ k)]
      rcases eq_or_ne (b j) 0 with h0 | h0
      · rw [h0]; simp
      exact (b j).as_sum_range_C_mul_X_pow' ((Polynomial.natDegree_lt_iff_degree_lt h0).2 (bd j))
    have vi : h.coeff i = v i := by
      rw [hh, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single i]
      · rw [Polynomial.coeff_monomial, if_pos rfl]
      · intro k _ hk
        rw [Polynomial.coeff_monomial, if_neg (fun e => hk (Fin.ext e))]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [← vi, ← bs, Polynomial.finsetSum_coeff]
    show ∑ c : Fin N × Fin δ, M i c * (b c.1).coeff c.2 = _
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    conv_rhs => rw [expand j, Finset.sum_mul, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm]
    rfl
  unfold Matrix.rank
  rw [range, finrank_top, Module.finrank_fin_fun]


end SparseRatInterp
