-- Prove2me | solution 1 for SymPolyOpt.PowerSumUB.roots_real_iff_hankel_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T03:35:04.249537+00:00
-- url     : https://prove2.me/submissions/2400c949-5f61-4cdb-921e-1deb0beef2d9

import Mathlib
import Definitions.hex_e1.hex_5e.Def_SymPolyOpt_PowerSumUB_Setting
open SymPolyOpt.PowerSumUB Polynomial Matrix ComplexConjugate

lemma quad_eq (m : ℕ) (R : Multiset ℂ) (x : Fin m → ℝ) :
    x ⬝ᵥ (SymPolyOpt.PowerSumLB.hankel m (fun k => ((R.map (· ^ k)).sum).re) *ᵥ x) =
      ((R.map fun r => (∑ j : Fin m, (x j : ℂ) * r ^ (j : ℕ)) ^ 2).sum).re := by
  induction R using Multiset.induction_on with
  | empty => simp [SymPolyOpt.PowerSumLB.hankel, mulVec, dotProduct]
  | cons a R ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_re, ← ih]
    simp only [SymPolyOpt.PowerSumLB.hankel, mulVec, dotProduct, Multiset.map_cons,
      Multiset.sum_cons, Complex.add_re]
    have key : ((∑ j : Fin m, (x j : ℂ) * a ^ (j : ℕ)) ^ 2).re =
        ∑ i : Fin m, x i * ∑ j : Fin m, (a ^ ((i : ℕ) + j)).re * x j := by
      rw [sq, Finset.sum_mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (x i : ℂ) * a ^ (i : ℕ) * ((x j : ℂ) * a ^ (j : ℕ)) =
        ((x i * x j : ℝ) : ℂ) * a ^ ((i : ℕ) + j) by push_cast; ring, Complex.re_ofReal_mul]
      ring
    rw [key]
    simp only [add_mul, mul_add, Finset.sum_add_distrib]

theorem solution (m : ℕ) (p : ℝ[X]) (_hp : p.Monic)
    (hdeg : p.natDegree = m) :
    (∀ z ∈ p.aroots ℂ, z.im = 0) ↔ (SymPolyOpt.PowerSumLB.hankel m (newtonSum p)).PosSemidef := by
  set R := p.aroots ℂ with hR
  have hcard : Multiset.card R = m := by
    rw [hR, ← hdeg]; exact IsAlgClosed.card_aroots_eq_natDegree
  have hconj : ∀ r ∈ R, conj r ∈ R := fun r hr => by
    rw [hR, mem_aroots] at hr ⊢
    refine ⟨hr.1, ?_⟩
    have := aeval_algHom_apply Complex.conjAe r p
    simpa [hr.2] using this
  have hre : ∀ S : Multiset ℂ, S.sum.re = (S.map Complex.re).sum := fun S =>
    map_multiset_sum Complex.reAddGroupHom S
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hherm : (SymPolyOpt.PowerSumLB.hankel m (newtonSum p)).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, SymPolyOpt.PowerSumLB.hankel, add_comm]
  refine ⟨fun h => ⟨hherm, fun x => ?_⟩, fun ⟨_, hpsd⟩ z hz => ?_⟩
  · simp only [star_trivial]
    have := quad_eq m R x
    change 0 ≤ x ⬝ᵥ (SymPolyOpt.PowerSumLB.hankel m (fun k => ((R.map (· ^ k)).sum).re)) *ᵥ x
    rw [this, hre, Multiset.map_map]
    refine Multiset.sum_nonneg fun v hv => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hv
    have : r = (r.re : ℂ) := Complex.ext (by simp) (by simpa using h r hr)
    rw [this]
    simp only [Function.comp, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      Complex.ofReal_re]
    positivity
  · by_contra him
    have hzc : conj z ∈ R := hconj z hz
    have hne : conj z ≠ z := fun h => him (by have := congrArg Complex.im h; simp at this; linarith)
    set D := R.toFinset.erase z with hD
    have hzD : ∀ r ∈ R, r ≠ z → r ∈ D := fun r hr hrz =>
      Finset.mem_erase.mpr ⟨hrz, Multiset.mem_toFinset.mpr hr⟩
    set Q : ℂ[X] := ∏ w ∈ D, (X - C w) with hQ
    have hQz : Q.eval z ≠ 0 := by
      rw [hQ, eval_prod, Finset.prod_ne_zero_iff]
      intro w hw
      simpa [sub_eq_zero] using (Finset.ne_of_mem_erase hw).symm
    set L : ℂ[X] := C (Complex.I / Q.eval z) * Q with hL
    have hLz : L.eval z = Complex.I := by simp [hL, hQz]
    have hL0 : ∀ r ∈ R, r ≠ z → L.eval r = 0 := fun r hr hrz => by
      have : Q.eval r = 0 := by
        rw [hQ, eval_prod]; exact Finset.prod_eq_zero (hzD r hr hrz) (by simp)
      simp [hL, this]
    have hdegL : L.natDegree < m := by
      have h1 : L.natDegree ≤ D.card :=
        (natDegree_C_mul_le _ _).trans (by simp [hQ])
      have h2 : D.card < m := by
        have := Multiset.toFinset_card_le R
        have : D.card = R.toFinset.card - 1 :=
          Finset.card_erase_of_mem (Multiset.mem_toFinset.mpr hz)
        have := Multiset.card_pos_iff_exists_mem.mpr ⟨z, hz⟩
        omega
      omega
    set x : Fin m → ℝ := fun j => (L.coeff j).re with hx
    have hP : ∀ r : ℂ, ∑ j : Fin m, (x j : ℂ) * r ^ (j : ℕ) =
        (L.eval r + conj (L.eval (conj r))) / 2 := fun r => by
      rw [eval_eq_sum_range' hdegL, eval_eq_sum_range' hdegL, map_sum,
        Fin.sum_univ_eq_sum_range (fun j => ((L.coeff j).re : ℂ) * r ^ j) m,
        ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.re_eq_add_conj]
      simp only [map_mul, map_pow, Complex.conj_conj]
      ring
    have hPz : (L.eval z + conj (L.eval (conj z))) / 2 = Complex.I / 2 := by
      rw [hLz, hL0 _ hzc hne]; simp
    set f : ℂ → ℝ := fun r => ((∑ j : Fin m, (x j : ℂ) * r ^ (j : ℕ)) ^ 2).re with hf
    have hfz : f z = -1 / 4 := by
      simp only [hf, hP, hPz]; norm_num [div_pow]
    have hfle : ∀ r ∈ R, f r ≤ 0 := fun r hr => by
      simp only [hf, hP]
      by_cases h1 : r = z
      · subst h1; rw [hPz]; norm_num [div_pow]
      · rw [hL0 r hr h1]
        by_cases h2 : conj r = z
        · rw [h2, hLz]; norm_num [div_pow]
        · rw [hL0 _ (hconj r hr) h2]; simp
    have h0 := hpsd x
    simp only [star_trivial] at h0
    change 0 ≤ x ⬝ᵥ (SymPolyOpt.PowerSumLB.hankel m (fun k => ((R.map (· ^ k)).sum).re)) *ᵥ x
      at h0
    rw [quad_eq, hre, Multiset.map_map] at h0
    change 0 ≤ (R.map f).sum at h0
    have key := Multiset.single_le_sum (s := R.map fun r => -f r)
      (by simpa using fun r hr => hfle r hr) (-f z) (Multiset.mem_map_of_mem _ hz)
    have hneg : (R.map fun r => -f r).sum = -(R.map f).sum := Multiset.sum_map_neg
    rw [hneg] at key
    linarith

