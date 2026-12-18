-- Prove2me | solution 1 for SoftmaxAttnFD.lemma_2_6
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T03:30:40.530109+00:00
-- url     : https://prove2.me/submissions/00826637-1cef-4078-87b0-e0331508111e

import Mathlib

open Finset Polynomial

/-- Apply Rolle between consecutive contacts with the exponential, then iterate. -/
private lemma exp_rolle {lo μ : ℝ} (n : ℕ) (a : ℝ) (P : ℝ[X])
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hz : ∀ i, lo ≤ x i ∧ a * Real.exp (-x i * μ) = P.eval (x i)) :
    ∃ c, lo ≤ c ∧ a * (-μ) ^ n * Real.exp (-c * μ) = (derivative^[n] P).eval c := by
  induction n generalizing a P with
  | zero =>
    exact ⟨x 0, (hz 0).1, by simpa using (hz 0).2⟩
  | succ n ih =>
    let f := fun t : ℝ => a * Real.exp (-t * μ) - P.eval t
    have hd (t : ℝ) : HasDerivAt f
        (a * (-μ) * Real.exp (-t * μ) - P.derivative.eval t) t := by
      rw [show a * (-μ) * Real.exp (-t * μ) =
          a * (Real.exp (-t * μ) * (-1 * μ)) by ring]
      exact ((((hasDerivAt_id' t).neg.mul_const μ).exp.const_mul a).sub (P.hasDerivAt t))
    have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
    have hfz (i) : f (x i) = 0 := sub_eq_zero.mpr (hz i).2
    have gap (i : Fin (n + 1)) : ∃ t ∈ Set.Ioo (x i.castSucc) (x i.succ), deriv f t = 0 :=
      exists_deriv_eq_zero (hx Fin.castSucc_lt_succ) hf.continuousOn
        ((hfz _).trans (hfz _).symm)
    choose y hy hy' using gap
    have hmono : StrictMono y := by
      intro i j hij
      exact (hy i).2.trans_le ((hx.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans
        (hy j).1.le)
    have hzero (i) : lo ≤ y i ∧ a * (-μ) * Real.exp (-y i * μ) = P.derivative.eval (y i) :=
      ⟨(hz i.castSucc).1.trans (hy i).1.le, sub_eq_zero.mp ((hd _).deriv.symm.trans (hy' i))⟩
    obtain ⟨c, hc, he⟩ := ih _ _ y hmono hzero
    refine ⟨c, hc, ?_⟩
    rw [pow_succ', ← mul_assoc, Function.iterate_succ_apply]
    exact he

private lemma top_derivative {n : ℕ} {P : ℝ[X]} (hm : P.Monic) (hd : P.natDegree = n) :
    derivative^[n] P = C (n.factorial : ℝ) := by
  have hz := natDegree_iterate_derivative P n
  rw [hd, Nat.sub_self, Nat.le_zero] at hz
  have hc := hm.coeff_natDegree
  rw [hd] at hc
  rw [eq_C_of_natDegree_eq_zero hz, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, hc, nsmul_eq_mul, mul_one]

private lemma prod_dist_le {n : ℕ} {τ : Fin n → ℝ} {β b : ℝ}
    (h : ∀ i, |β - τ i| ≤ b) (s : Finset (Fin n)) :
    |∏ i ∈ s, (β - τ i)| ≤ b ^ s.card := by
  rw [abs_prod, ← prod_const]
  exact prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => h i

/-- The coefficient of the monic nodal polynomial is controlled uniformly in `μ`. -/
private lemma exp_error {n : ℕ} {τ : Fin n → ℝ} {lo μ β : ℝ} {P : ℝ[X]}
    (hinj : Function.Injective τ) (hlo : 0 < lo) (hμ : 0 ≤ μ) (hβ : lo ≤ β)
    (ht : ∀ i, lo ≤ τ i) (hdist : ∀ i, |β - τ i| ≤ lo * (3 / 4))
    (hdeg : P.degree < (n : ℕ)) (hp : ∀ i, P.eval (τ i) = Real.exp (-τ i * μ)) :
    |Real.exp (-β * μ) - P.eval β| ≤ (3 / 4 : ℝ) ^ n := by
  by_cases hn : β ∈ univ.image τ
  · obtain ⟨i, _, rfl⟩ := mem_image.mp hn
    rw [hp, sub_self, abs_zero]
    positivity
  let W := Lagrange.nodal univ τ
  have hw : W.eval β ≠ 0 := Lagrange.eval_nodal_not_at_node fun i hi he =>
    hn (mem_image.mpr ⟨i, hi, he.symm⟩)
  let A := (Real.exp (-β * μ) - P.eval β) / W.eval β
  have ha : A * W.eval β = Real.exp (-β * μ) - P.eval β := div_mul_cancel₀ _ hw
  let s := insert β (univ.image τ)
  have hs : s.card = n + 1 := by
    rw [show s = insert β (univ.image τ) from rfl, card_insert_of_notMem hn,
      card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hz (t : ℝ) (hts : t ∈ s) :
      lo ≤ t ∧ 1 * Real.exp (-t * μ) = (P + C A * W).eval t := by
    rw [one_mul, eval_add, eval_mul, eval_C]
    rcases mem_insert.mp hts with he | he
    · rw [he, ha]
      exact ⟨hβ, by ring⟩
    · obtain ⟨i, _, rfl⟩ := mem_image.mp he
      have hw0 : W.eval (τ i) = 0 := Lagrange.eval_nodal_at_node (mem_univ i)
      rw [hp, hw0, mul_zero, add_zero]
      exact ⟨ht i, rfl⟩
  obtain ⟨c, hc, he⟩ := exp_rolle n 1 (P + C A * W) (s.orderEmbOfFin hs)
    (s.orderEmbOfFin hs).strictMono (fun i => hz _ (s.orderEmbOfFin_mem hs i))
  have hwd : W.natDegree = n := by simp [W, Lagrange.natDegree_nodal]
  rw [one_mul, iterate_map_add, iterate_derivative_eq_zero_of_degree_lt hdeg, zero_add,
    iterate_derivative_C_mul, top_derivative Lagrange.nodal_monic hwd, eval_mul,
    eval_C, eval_C] at he
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have habs := congrArg abs he
  rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg hμ, abs_of_pos (Real.exp_pos _),
    abs_mul, abs_of_pos hfac] at habs
  have hA : |A| * lo ^ n ≤ 1 := by
    calc
      |A| * lo ^ n = (lo * μ) ^ n / n.factorial * Real.exp (-c * μ) := by
        rw [mul_pow, div_mul_eq_mul_div, mul_assoc, habs]
        field_simp
      _ ≤ Real.exp (c * μ) * Real.exp (-c * μ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact (Real.pow_div_factorial_le_exp _ (by positivity) n).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hμ))
      _ = 1 := by rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  have hW : |W.eval β| ≤ (lo * (3 / 4)) ^ n := by
    simpa only [W, Lagrange.eval_nodal, card_univ, Fintype.card_fin] using
      prod_dist_le hdist univ
  rw [← ha, abs_mul]
  refine (mul_le_mul_of_nonneg_left hW (abs_nonneg A)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hA

/-- Split the index distances at `i`: the two products are factorials. -/
private lemma index_prod {n : ℕ} (i : Fin n) :
    ∏ j ∈ univ.erase i, |(i.val : ℝ) - j.val| =
      (i.val.factorial : ℝ) * (n - 1 - i.val).factorial := by
  let f (j : ℕ) := if i.val = j then (1 : ℝ) else |(i.val : ℝ) - j|
  have hsplit := prod_range_add f (i.val + 1) (n - 1 - i.val)
  rw [show i.val + 1 + (n - 1 - i.val) = n by omega, prod_range_succ] at hsplit
  calc
    _ = ∏ j ∈ univ.erase i, f j.val := by
      refine prod_congr rfl fun j hj => ?_
      exact (if_neg (fun h => (mem_erase.mp hj).1 (Fin.ext h.symm))).symm
    _ = ∏ j ∈ range n, f j := by
      rw [prod_erase _ (by simp [f]), Fin.prod_univ_eq_prod_range f]
    _ = _ := by
      rw [hsplit, show f i.val = 1 by simp [f], mul_one, ← prod_range_reflect f i.val,
        Nat.factorial_eq_prod_range_add_one, Nat.factorial_eq_prod_range_add_one,
        Nat.cast_prod, Nat.cast_prod]
      congr 1
      · refine prod_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        have hl : i.val - 1 - j < i.val := by omega
        dsimp only [f]
        rw [if_neg hl.ne', abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hl.le)),
          ← Nat.cast_sub hl.le]
        congr 1
        omega
      · refine prod_congr rfl fun j _ => ?_
        have hr : i.val < i.val + 1 + j := by omega
        dsimp only [f]
        rw [if_neg hr.ne, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hr.le)),
          ← Nat.cast_sub hr.le]
        congr 1
        omega

private lemma lebesgue_bound {n : ℕ} (hn : 2 ≤ n) {τ : Fin n → ℝ} {β d : ℝ}
    (hd : 0 < d) (hstep : ∀ i j, τ i - τ j = d * ((i.val : ℝ) - j.val))
    (hdist : ∀ i, |β - τ i| ≤ d * (3 / 2 * ((n - 1 : ℕ) : ℝ))) :
    ∑ i, |∏ j ∈ univ.erase i, (β - τ j) / (τ i - τ j)| ≤ (9 : ℝ) ^ (n - 1) := by
  let m := n - 1
  let B := (3 / 2 : ℝ) * m
  have hcard (i : Fin n) : (univ.erase i).card = m := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  have hterm (i : Fin n) : |∏ j ∈ univ.erase i, (β - τ j) / (τ i - τ j)| ≤
      (m.choose i.val : ℝ) * (B ^ m / m.factorial) := by
    have hden : |∏ j ∈ univ.erase i, (τ i - τ j)| =
        d ^ m * ((i.val.factorial : ℝ) * (m - i.val).factorial) := by
      rw [abs_prod]
      simp_rw [hstep, abs_mul, abs_of_pos hd]
      rw [prod_mul_distrib, prod_const, hcard, index_prod]
    have hnum := prod_dist_le hdist (univ.erase i)
    rw [hcard] at hnum
    rw [prod_div_distrib, abs_div, hden]
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq ?_
    have hi : i.val ≤ m := by unfold m; omega
    have hchoose : (m.choose i.val : ℝ) * i.val.factorial * (m - i.val).factorial =
        m.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
    rw [mul_pow, mul_div_mul_left _ _ (pow_pos hd m).ne', ← mul_div_assoc]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    rw [← hchoose]
    unfold B m
    ring
  have hsum : ∑ i : Fin n, (m.choose i.val : ℝ) = (2 : ℝ) ^ m := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (m.choose k : ℝ))]
    have h := Nat.sum_range_choose m
    rw [show m + 1 = n by unfold m; omega] at h
    exact_mod_cast h
  have hexp : (m : ℝ) ^ m / m.factorial ≤ (3 : ℝ) ^ m := by
    refine (Real.pow_div_factorial_le_exp _ (by positivity) m).trans ?_
    simpa only [← Real.exp_nat_mul, mul_one] using
      pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le m
  refine (sum_le_sum fun i _ => hterm i).trans ?_
  rw [← sum_mul, hsum, ← mul_div_assoc, ← mul_pow,
    show 2 * B = 3 * (m : ℝ) by unfold B; ring, mul_pow, mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 3 ^ m)).trans_eq ?_
  rw [← mul_pow, show (3 : ℝ) * 3 = 9 by norm_num]

theorem solution(nint : ℕ) (hn : 2 ≤ nint) (βlo : ℝ) (hβ : 0 < βlo) (τ : Fin nint → ℝ)
    (hτ : ∀ ℓ, τ ℓ = βlo * (5 / 4 + (ℓ.val : ℝ) / (2 * ((nint : ℝ) - 1))))
    (L : Fin nint → ℝ → ℝ)
    (hL : ∀ ℓ β, L ℓ β = ∏ ℓ' ∈ Finset.univ.erase ℓ, (β - τ ℓ') / (τ ℓ - τ ℓ')) :
    (∀ y : Fin nint → ℝ, ∃ R : Polynomial ℝ, R.degree < (nint : ℕ) ∧
      (∀ β, R.eval β = ∑ ℓ, L ℓ β * y ℓ) ∧ ∀ ℓ, R.eval (τ ℓ) = y ℓ) ∧
    (∀ μ β : ℝ, 0 ≤ μ → βlo ≤ β → β ≤ 2 * βlo →
      |Real.exp (-β * μ) - ∑ ℓ, L ℓ β * Real.exp (-τ ℓ * μ)| ≤ (3 / 4 : ℝ) ^ nint ∧
      ∑ ℓ, |L ℓ β| ≤ (9 : ℝ) ^ (nint - 1)) := by
  have hm : 0 < (nint : ℝ) - 1 := by
    have : (2 : ℝ) ≤ nint := by exact_mod_cast hn
    linarith
  let d := βlo / (2 * ((nint : ℝ) - 1))
  have hd : 0 < d := by unfold d; positivity
  have hstep (i j) : τ i - τ j = d * ((i.val : ℝ) - j.val) := by
    rw [hτ, hτ]
    unfold d
    ring
  have hinj : Function.Injective τ := by
    intro i j hij
    have h := hstep i j
    rw [hij, sub_self, eq_comm, mul_eq_zero, or_iff_right hd.ne', sub_eq_zero] at h
    exact Fin.ext (by exact_mod_cast h)
  have interp (y : Fin nint → ℝ) : ∃ R : ℝ[X], R.degree < (nint : ℕ) ∧
      (∀ β, R.eval β = ∑ ℓ, L ℓ β * y ℓ) ∧ ∀ ℓ, R.eval (τ ℓ) = y ℓ := by
    refine ⟨Lagrange.interpolate univ τ y, ?_, ?_, ?_⟩
    · simpa using Lagrange.degree_interpolate_lt y (hinj.injOn (s := ↑(univ : Finset (Fin nint))))
    · intro β
      simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, Lagrange.basis,
        eval_prod, Lagrange.basisDivisor, eval_sub, eval_X, hL, div_eq_mul_inv, mul_comm]
    · exact fun i => Lagrange.eval_interpolate_at_node y hinj.injOn (mem_univ i)
  refine ⟨interp, ?_⟩
  intro μ β hμ hlo hhi
  have hnodes (i) : βlo * (5 / 4) ≤ τ i ∧ τ i ≤ βlo * (7 / 4) := by
    rw [hτ]
    refine ⟨mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hβ.le,
      mul_le_mul_of_nonneg_left ?_ hβ.le⟩
    have hi : (i.val : ℝ) + 1 ≤ nint := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have : (i.val : ℝ) / (2 * ((nint : ℝ) - 1)) ≤ 1 / 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hdist (i) : |β - τ i| ≤ βlo * (3 / 4) := by
    rw [abs_le]
    constructor <;> linarith [(hnodes i).1, (hnodes i).2]
  constructor
  · obtain ⟨P, hdeg, heval, hp⟩ := interp (fun i => Real.exp (-τ i * μ))
    rw [← heval β]
    exact exp_error hinj hβ hμ hlo (fun i => by linarith [(hnodes i).1]) hdist hdeg hp
  · simp_rw [hL]
    apply lebesgue_bound hn hd hstep
    have hscale : d * (3 / 2 * ((nint - 1 : ℕ) : ℝ)) = βlo * (3 / 4) := by
      rw [Nat.cast_sub (by omega : 1 ≤ nint), Nat.cast_one]
      unfold d
      field_simp
      ring
    rw [hscale]
    exact hdist