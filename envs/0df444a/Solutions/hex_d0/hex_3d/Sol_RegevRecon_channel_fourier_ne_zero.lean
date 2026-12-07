-- Prove2me | solution 1 for RegevRecon.channel_fourier_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:57:46.023196+00:00
-- url     : https://prove2.me/submissions/bc87c6e7-7f30-4c4a-a9fe-b45726d686ef

import Mathlib
import Definitions.hex_f4.hex_5e.Def_RegevRecon_Messages

open Polynomial

lemma RegevRecon_cf_zeta_pow {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    RegevRecon.zeta x = Complex.exp (2 * Real.pi * Complex.I / p) ^ x.val := by
  rw [RegevRecon.zeta, ← Complex.exp_nat_mul]; congr 1; ring

lemma RegevRecon_cf_prim (p : ℕ) [hp : Fact p.Prime] :
    IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p :=
  Complex.isPrimitiveRoot_exp p hp.out.ne_zero

lemma RegevRecon_cf_zeta_add {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    RegevRecon.zeta (x + y) = RegevRecon.zeta x * RegevRecon.zeta y := by
  have h : ∀ z : ZMod p, RegevRecon.zeta z = ((ZMod.toCircle z : Circle) : ℂ) := fun z => by
    rw [ZMod.toCircle_apply]; rfl
  rw [h, h, h, AddChar.map_add_eq_mul, Circle.coe_mul]

lemma RegevRecon_cf_sum_univ {p : ℕ} [hp : Fact p.Prime] (b : ZMod p) (hb : b ≠ 0) :
    ∑ a : ZMod p, RegevRecon.zeta (a * b) = 0 := by
  have hshift : ∑ a : ZMod p, RegevRecon.zeta ((a + 1) * b) = ∑ a : ZMod p, RegevRecon.zeta (a * b) :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun a => RegevRecon.zeta (a * b))
  have hmul : ∑ a : ZMod p, RegevRecon.zeta ((a + 1) * b) = RegevRecon.zeta b * ∑ a : ZMod p, RegevRecon.zeta (a * b) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [add_mul, one_mul, RegevRecon_cf_zeta_add, mul_comm]
  have hne : RegevRecon.zeta b ≠ 1 := by
    rw [RegevRecon_cf_zeta_pow]
    exact (RegevRecon_cf_prim p).pow_ne_one_of_pos_of_lt
      ((ZMod.val_ne_zero b).mpr hb) (ZMod.val_lt b)
  have h := hshift.symm.trans hmul
  have : (RegevRecon.zeta b - 1) * ∑ a : ZMod p, RegevRecon.zeta (a * b) = 0 := by rw [sub_mul, ← h]; ring
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)

lemma RegevRecon_cf_sum_ne_zero {p : ℕ} [hp : Fact p.Prime] (T : Finset (ZMod p))
    (hT : T.Nonempty) (hT' : T ≠ Finset.univ) : ∑ x ∈ T, RegevRecon.zeta x ≠ 0 := by
  intro h0
  set f : ℚ[X] := ∑ x ∈ T, X ^ x.val with hf
  have hcoeff : ∀ y : ZMod p, f.coeff y.val = if y ∈ T then 1 else 0 := by
    intro y
    rw [hf, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_X_pow]
    by_cases hy : y ∈ T
    · rw [if_pos hy, Finset.sum_eq_single y]
      · simp
      · intro x _ hx; rw [if_neg]; intro h; exact hx (ZMod.val_injective p h.symm)
      · intro h; exact absurd hy h
    · rw [if_neg hy]; refine Finset.sum_eq_zero fun x hx => ?_
      rw [if_neg]; intro h; exact hy (ZMod.val_injective p h ▸ hx)
  have haeval : aeval (Complex.exp (2 * Real.pi * Complex.I / p)) f = 0 := by
    rw [hf, map_sum]; simp_rw [aeval_X_pow, ← RegevRecon_cf_zeta_pow]; exact h0
  have hdvd : cyclotomic p ℚ ∣ f := by
    rw [cyclotomic_eq_minpoly_rat (RegevRecon_cf_prim p) hp.out.pos]
    exact minpoly.dvd ℚ _ haeval
  obtain ⟨g, hg⟩ := hdvd
  obtain ⟨x0, hx0⟩ := hT
  obtain ⟨x1, hx1⟩ : ∃ x1, x1 ∉ T := by
    by_contra hc; push Not at hc; exact hT' (Finset.eq_univ_of_forall hc)
  have hf0 : f ≠ 0 := by
    intro hz; have := hcoeff x0; rw [hz, if_pos hx0] at this; simp at this
  have hg0 : g ≠ 0 := by rintro rfl; exact hf0 (by rw [hg, mul_zero])
  have hdegf : f.natDegree ≤ p - 1 := by
    rw [hf]; refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
    rw [natDegree_X_pow]; have := ZMod.val_lt x; omega
  have hcyc0 : cyclotomic p ℚ ≠ 0 := cyclotomic_ne_zero p ℚ
  have hdeg : f.natDegree = (p - 1) + g.natDegree := by
    rw [hg, natDegree_mul hcyc0 hg0, natDegree_cyclotomic, Nat.totient_prime hp.out]
  have hgc : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have hc : ∀ y : ZMod p, f.coeff y.val = g.coeff 0 := by
    intro y
    rw [hg, hgc, coeff_mul_C, cyclotomic_prime, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single y.val]
    · simp
    · intro i _ hi; rw [if_neg (Ne.symm hi)]
    · intro h; exact absurd (Finset.mem_range.mpr (ZMod.val_lt y)) h
  have h1 := hcoeff x0; have h2 := hcoeff x1
  rw [if_pos hx0, hc] at h1; rw [if_neg hx1, hc] at h2
  rw [h1] at h2; exact one_ne_zero h2

theorem solution {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (hS : S.Nonempty)
    (hS' : S ≠ Finset.univ) (β : ℝ) (hβ : 0 < β) (b : ZMod p) (hb : b ≠ 0) :
    (∃ c : ℝ, 0 < c ∧ RegevRecon.fourier (RegevRecon.channel S β) b = (c : ℂ) * ∑ a ∈ S, RegevRecon.zeta (a * b)) ∧
      ∑ a ∈ S, RegevRecon.zeta (a * b) ≠ 0 ∧ RegevRecon.fourier (RegevRecon.channel S β) b ≠ 0 := by
  have hp := (Fact.out : p.Prime)
  set e := Real.exp (-β) with he
  have he1 : e < 1 := by
    have := Real.exp_lt_exp.mpr (show -β < 0 by linarith); simpa [he] using this
  have he0 : 0 < e := Real.exp_pos _
  have hcard : S.card < p := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS')
    simpa [ZMod.card] using this
  have hcB : 0 < RegevRecon.cBeta S β := by
    unfold RegevRecon.cBeta
    have : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have : (S.card : ℝ) < p := by exact_mod_cast hcard
    nlinarith
  have hfour : RegevRecon.fourier (RegevRecon.channel S β) b =
      (((1 - e) / RegevRecon.cBeta S β : ℝ) : ℂ) * ∑ a ∈ S, RegevRecon.zeta (a * b) := by
    have hsplit : ∀ a : ZMod p, ((RegevRecon.channel S β a : ℝ) : ℂ) * RegevRecon.zeta (a * b) =
        ((e / RegevRecon.cBeta S β : ℝ) : ℂ) * RegevRecon.zeta (a * b) +
          (((1 - e) / RegevRecon.cBeta S β : ℝ) : ℂ) * (if a ∈ S then RegevRecon.zeta (a * b) else 0) := by
      intro a
      unfold RegevRecon.channel RegevRecon.wBeta
      by_cases ha : a ∈ S
      · simp [ha, ← he]; ring
      · simp [ha, ← he]
    unfold RegevRecon.fourier
    rw [Finset.sum_congr rfl fun a _ => hsplit a, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, RegevRecon_cf_sum_univ b hb, mul_zero, zero_add, Finset.sum_ite_mem,
      Finset.univ_inter]
  have hsum : ∑ a ∈ S, RegevRecon.zeta (a * b) ≠ 0 := by
    have hinj : Function.Injective (fun a : ZMod p => a * b) := mul_left_injective₀ hb
    rw [← Finset.sum_image (fun x _ y _ h => hinj h)]
    apply RegevRecon_cf_sum_ne_zero
    · exact hS.image _
    · intro h
      have := congrArg Finset.card h
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card] at this
      omega
  have hpos : 0 < (1 - e) / RegevRecon.cBeta S β := div_pos (by linarith) hcB
  refine ⟨⟨_, hpos, hfour⟩, hsum, ?_⟩
  rw [hfour]
  exact mul_ne_zero (by exact_mod_cast hpos.ne') hsum
