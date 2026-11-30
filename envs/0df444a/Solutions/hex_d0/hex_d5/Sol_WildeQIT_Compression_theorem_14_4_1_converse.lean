-- Prove2me | solution 1 for WildeQIT.Compression.theorem_14_4_1_converse
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:38:35.14784+00:00
-- url     : https://prove2.me/submissions/efe14b67-3ed4-40a2-b036-32fcffc32ab9

import Definitions.hex_9e.hex_a1.Def_WildeQIT_entropy
import Definitions.hex_74.hex_a2.Def_WildeQIT_sourceCode
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
namespace WCA
open WildeQIT
variable {α : Type} [Fintype α]

theorem sum_prod_iid (p : FinDist α) (n : ℕ) (f : Fin n → α → ℝ) :
    ∑ x : Fin n → α, ∏ i, f i (x i) = ∏ i, ∑ a, f i a := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset α)) f
  simp only [Fintype.piFinset_univ] at h
  exact h.symm

/-- Chebyshev for sample means of any function on the alphabet, over the support. -/
theorem cheb (p : FinDist α) (f : α → ℝ) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (hn : 0 < n) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → α => δ < |(∑ i, f (x i)) / n - ∑ a, p.prob a * f a|), (p.iid n).prob x
      ≤ (∑ a, p.prob a * (f a - ∑ b, p.prob b * f b)^2) / (n * δ^2) := by
  classical
  set μ := ∑ a, p.prob a * f a with hμ
  set g : α → ℝ := fun a => f a - μ with hg
  set V := ∑ a, p.prob a * g a ^ 2 with hV
  have g0 : ∑ a, p.prob a * g a = 0 := by
    simp only [hg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_eq_one, one_mul, ← hμ, sub_self]
  have second : ∑ x : Fin n → α, (p.iid n).prob x * (∑ i, g (x i))^2 = n * V := by
    have e : ∀ x : Fin n → α, (p.iid n).prob x * (∑ i, g (x i))^2
        = ∑ i, ∑ j, (p.iid n).prob x * (g (x i) * g (x j)) := by
      intro x
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => Finset.mul_sum _ _ _)
    rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_comm]
    have inner : ∀ i, ∑ x : Fin n → α, ∑ j, (p.iid n).prob x * (g (x i) * g (x j)) = V := by
      intro i
      rw [Finset.sum_comm]
      have term : ∀ j, ∑ x : Fin n → α, (p.iid n).prob x * (g (x i) * g (x j)) = if i = j then V else 0 := by
        intro j
        set F : Fin n → α → ℝ := fun k a => p.prob a * ((if k = i then g a else 1) * (if k = j then g a else 1)) with hF
        have pr : ∀ x : Fin n → α, (p.iid n).prob x * (g (x i) * g (x j)) = ∏ k, F k (x k) := by
          intro x
          simp only [hF, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true, FinDist.iid_prob]
        rw [Finset.sum_congr rfl (fun x _ => pr x), sum_prod_iid p]
        split_ifs with h
        · subst h
          have : ∀ k, ∑ a, F k a = if k = i then V else 1 := by
            intro k
            by_cases hk : k = i
            · simp only [hF, if_pos hk, hV, sq]
            · simp only [hF, if_neg hk, mul_one, p.sum_eq_one]
          rw [Finset.prod_congr rfl (fun k _ => this k), Finset.prod_ite_eq', if_pos (Finset.mem_univ _)]
        · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp only [hF, if_true, if_neg h, mul_one]
          exact g0
      rw [Finset.sum_congr rfl (fun j _ => term j), Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl (fun i _ => inner i), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have nR : (0:ℝ) < n := by exact_mod_cast hn
  have key : (n * δ)^2 * ∑ x ∈ Finset.univ.filter (fun x : Fin n → α => δ < |(∑ i, f (x i)) / n - μ|), (p.iid n).prob x
      ≤ n * V := by
    rw [← second, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (fun x hx => ?_)) (Finset.sum_le_univ_sum_of_nonneg (fun x => mul_nonneg ((p.iid n).nonneg x) (sq_nonneg _)))
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ ((p.iid n).nonneg x)
    have h := (Finset.mem_filter.1 hx).2
    have e : (∑ i, f (x i)) / n - μ = (∑ i, g (x i)) / n := by
      simp only [hg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [e, abs_div, abs_of_pos nR, lt_div_iff₀ nR] at h
    rw [← sq_abs (∑ i, g (x i))]
    exact pow_le_pow_left₀ (mul_nonneg nR.le hδ.le) (by linarith) 2
  rw [le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_left ?_ nR
  refine le_trans (le_of_eq ?_) key
  ring

/-- The typical set has probability tending to one. -/
theorem typ_prob (p : FinDist α) (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, 1 - ε ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin n → α =>
      0 < (p.iid n).prob x ∧ |(-(1 / (n : ℝ)) * Real.logb 2 ((p.iid n).prob x)) - (-∑ a, p.prob a * Real.logb 2 (p.prob a))| ≤ δ), (p.iid n).prob x := by
  classical
  set f : α → ℝ := fun a => -Real.logb 2 (p.prob a) with hf
  set V := ∑ a, p.prob a * (f a - ∑ b, p.prob b * f b)^2 with hV
  have V0 : 0 ≤ V := Finset.sum_nonneg (fun a _ => mul_nonneg (p.nonneg a) (sq_nonneg _))
  refine ⟨⌈V / (δ^2 * ε)⌉₊ + 1, fun n hn => ?_⟩
  have n0 : 0 < n := by omega
  have nR : (0:ℝ) < n := by exact_mod_cast n0
  have nbig : V / (δ^2 * ε) ≤ n := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega : ⌈V / (δ^2 * ε)⌉₊ ≤ n)
  have bad := cheb p f δ hδ n n0
  have small : V / (n * δ^2) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at nbig
    linarith
  set T := Finset.univ.filter (fun x : Fin n → α =>
      0 < (p.iid n).prob x ∧ |(-(1 / (n : ℝ)) * Real.logb 2 ((p.iid n).prob x)) - (-∑ a, p.prob a * Real.logb 2 (p.prob a))| ≤ δ) with hT
  set B := Finset.univ.filter (fun x : Fin n → α => δ < |(∑ i, f (x i)) / n - ∑ a, p.prob a * f a|) with hB
  have comp : ∑ x ∈ Finset.univ.filter (fun x => x ∉ T), (p.iid n).prob x ≤ ∑ x ∈ B, (p.iid n).prob x := by
    rw [Finset.sum_filter, hB, Finset.sum_filter]
    refine Finset.sum_le_sum (fun x _ => ?_)
    by_cases hx : x ∈ T
    · rw [if_neg (not_not.2 hx)]
      split_ifs
      · exact (p.iid n).nonneg x
      · exact le_rfl
    rw [if_pos hx]
    rcases ((p.iid n).nonneg x).eq_or_lt with h | h
    · rw [← h]; split_ifs <;> exact le_rfl
    refine le_of_eq (if_pos ?_).symm
    have nz : ∀ i, p.prob (x i) ≠ 0 := by
      intro i hi
      have : (p.iid n).prob x = 0 := by
        rw [FinDist.iid_prob]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      exact h.ne' this
    have lg : Real.logb 2 ((p.iid n).prob x) = ∑ i, Real.logb 2 (p.prob (x i)) := by
      rw [FinDist.iid_prob, Real.logb_prod _ _ (fun i _ => nz i)]
    have h1 : (∑ i, f (x i)) / n = -(1 / (n : ℝ)) * Real.logb 2 ((p.iid n).prob x) := by
      rw [lg]
      simp only [hf, Finset.sum_neg_distrib]
      ring
    have h2 : ∑ a, p.prob a * f a = -∑ a, p.prob a * Real.logb 2 (p.prob a) := by
      simp only [hf, mul_neg, Finset.sum_neg_distrib]
    rw [h1, h2]
    by_contra hc
    exact hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, not_lt.1 hc⟩)
  have total := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ T) (fun x => (p.iid n).prob x)
  rw [(p.iid n).sum_eq_one, Finset.filter_mem_eq_inter, Finset.univ_inter] at total
  have := comp.trans (bad.trans small)
  linarith

/-- Pointwise bounds on typical sequences. -/
theorem typ_bounds {n : ℕ} (hn : 0 < n) (P H δ : ℝ) (hP : 0 < P) (h : |(-(1 / (n : ℝ)) * Real.logb 2 P) - H| ≤ δ) :
    (2:ℝ) ^ (-((n:ℝ) * (H + δ))) ≤ P ∧ P ≤ (2:ℝ) ^ (-((n:ℝ) * (H - δ))) := by
  have nR : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_le] at h
  have e : (2:ℝ) ^ (Real.logb 2 P) = P := Real.rpow_logb two_pos (by norm_num) hP
  have m : (n:ℝ) * (-(1 / (n : ℝ)) * Real.logb 2 P) = - Real.logb 2 P := by field_simp
  have a := mul_le_mul_of_nonneg_left h.1 nR.le
  have b := mul_le_mul_of_nonneg_left h.2 nR.le
  rw [mul_sub, m] at a b
  constructor
  · conv_rhs => rw [← e]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [mul_add]; linarith)
  · conv_lhs => rw [← e]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [mul_sub]; linarith)

end WCA
end

/-!
Wilde, *From Classical to Quantum Shannon Theory*, arXiv:1106.1445v8, Theorem 14.4.1, converse
theorem, p. 430.
-/

namespace WildeQIT.Compression

/-- **Theorem 14.4.1, converse theorem** (Wilde, arXiv:1106.1445v8, pp. 430–431).
No rate below the entropy is achievable: every achievable compression rate `R` for the i.i.d.
source `X` satisfies `R ≥ H(X)`.

Formalization Note: the source `X` is a distribution `p` on a finite alphabet `α`, entropy in
bits; achievability is `WildeQIT.IsAchievableSourceRate` (§14.4: an `(n, R + δ, ε)` source code
for all `ε ∈ (0, 1)`, `δ > 0` and sufficiently large `n`). -/
theorem _root_.solution {α : Type} [Fintype α] [DecidableEq α] (p : FinDist α)
    (R : ℝ) (hR : IsAchievableSourceRate p R) : entropy p ≤ R  := by
  classical
  by_contra hc
  push Not at hc
  set H := WildeQIT.entropy p with hH
  have ent : H = -∑ a, p.prob a * Real.logb 2 (p.prob a) := rfl
  set g : ℝ := H - R with hg
  have g0 : 0 < g := by rw [hg]; linarith
  obtain ⟨N1, h1⟩ := hR (1/4) (by norm_num) (by norm_num) (g/4) (by linarith)
  obtain ⟨N2, h2⟩ := WCA.typ_prob p (1/4) (by norm_num) (g/4) (by linarith)
  set n := max (max N1 N2) (⌈4/g⌉₊ + 1) with hn
  have n0 : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have nbig : 4/g ≤ n := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _)
  obtain ⟨M, hM, c, herr⟩ := h1 n (le_trans (le_max_left _ _) (le_max_left _ _))
  have pr := h2 n (le_trans (le_max_right _ _) (le_max_left _ _))
  set T := Finset.univ.filter (fun x : Fin n → α =>
      0 < (p.iid n).prob x ∧ |(-(1 / (n : ℝ)) * Real.logb 2 ((p.iid n).prob x)) - (-∑ a, p.prob a * Real.logb 2 (p.prob a))| ≤ g/4) with hT
  set S := Finset.univ.filter (fun x : Fin n → α => c.dec (c.enc x) = x) with hS
  have Sc : S.card ≤ M := by
    have : S ⊆ Finset.univ.image c.dec := by
      intro x hx
      exact Finset.mem_image.2 ⟨c.enc x, Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
    refine (Finset.card_le_card this).trans (Finset.card_image_le.trans (le_of_eq ?_))
    rw [Finset.card_univ, Fintype.card_fin]
  have split : ∑ x ∈ T, (p.iid n).prob x ≤ ∑ x ∈ T ∩ S, (p.iid n).prob x + c.errorProb p := by
    have e := Finset.sum_filter_add_sum_filter_not T (fun x => x ∈ S) (fun x => (p.iid n).prob x)
    rw [Finset.filter_mem_eq_inter] at e
    rw [← e]
    refine add_le_add le_rfl ?_
    unfold WildeQIT.SourceCode.errorProb
    rw [Finset.sum_filter]
    have nn : ∀ x, 0 ≤ (if c.dec (c.enc x) = x then 0 else (p.iid n).prob x) := by
      intro x
      split_ifs
      · exact le_rfl
      · exact (p.iid n).nonneg x
    refine le_trans (Finset.sum_le_sum (g := fun x => if c.dec (c.enc x) = x then 0 else (p.iid n).prob x) (fun x _ => ?_)) (Finset.sum_le_univ_sum_of_nonneg nn)
    have iff : x ∈ S ↔ c.dec (c.enc x) = x := by
      rw [hS, Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ _)
    by_cases hx : c.dec (c.enc x) = x
    · rw [if_neg (not_not.2 (iff.2 hx))]; exact nn x
    · rw [if_pos (fun h => hx (iff.1 h)), if_neg hx]
  have good : ∑ x ∈ T ∩ S, (p.iid n).prob x ≤ (M:ℝ) * (2:ℝ) ^ (-((n:ℝ) * (H - g/4))) := by
    have up : ∀ x ∈ T ∩ S, (p.iid n).prob x ≤ (2:ℝ) ^ (-((n:ℝ) * (H - g/4))) := by
      intro x hx
      have m := (Finset.mem_filter.1 (Finset.mem_inter.1 hx).1).2
      rw [ent]
      exact (WCA.typ_bounds n0 _ _ _ m.1 m.2).2
    refine (Finset.sum_le_sum up).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans Sc)
      (Real.rpow_nonneg zero_le_two _)
  have tiny : (M:ℝ) * (2:ℝ) ^ (-((n:ℝ) * (H - g/4))) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg zero_le_two _)).trans ?_
    rw [← Real.rpow_add two_pos]
    have ex : (n:ℝ) * (R + g/4) + -((n:ℝ) * (H - g/4)) ≤ -2 := by
      have : 4 ≤ (n:ℝ) * g := by rwa [div_le_iff₀ g0] at nbig
      have e : (n:ℝ) * (R + g/4) + -((n:ℝ) * (H - g/4)) = -((n:ℝ) * g / 2) := by rw [hg]; ring
      rw [e]; linarith
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two ex).trans (le_of_eq ?_)
    rw [Real.rpow_neg zero_le_two, Real.rpow_two]; norm_num
  linarith


end WildeQIT.Compression

