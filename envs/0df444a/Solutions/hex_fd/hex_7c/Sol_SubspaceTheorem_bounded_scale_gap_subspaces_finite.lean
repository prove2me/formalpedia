-- Prove2me | solution 1 for SubspaceTheorem.bounded_scale_gap_subspaces_finite
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-11-28T17:35:44.837723+00:00
-- url     : https://prove2.me/submissions/11f59279-bafd-411a-91a7-264cd7968df7

import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Definitions.hex_14.hex_fa.Def_SubspaceTheorem_compound_lattice

set_option autoImplicit false

namespace SubspaceTheorem

open scoped BigOperators

/-! ### Auxiliary `ℚ` and `ℚ_[p]` denominator helpers -/

private lemma rat_den_dvd_of_mul_eq_int_aux (x : ℚ) (d : ℕ) (z : ℤ)
    (h : (d : ℚ) * x = (z : ℚ)) : x.den ∣ d := by
  have hx_den_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
  have hx_mul : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
  have hq : (((d : ℤ) * x.num : ℤ) : ℚ) = ((z * (x.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc
      (d : ℚ) * (x.num : ℚ) = (d : ℚ) * (x * (x.den : ℚ)) := by rw [hx_mul]
      _ = ((d : ℚ) * x) * (x.den : ℚ) := by ring
      _ = (z : ℚ) * (x.den : ℚ) := by rw [h]
  have hz_eq : (d : ℤ) * x.num = z * (x.den : ℤ) := Int.cast_injective hq
  have hnat : d * x.num.natAbs = z.natAbs * x.den := by
    have := congrArg Int.natAbs hz_eq
    simpa [Int.natAbs_mul] using this
  have hdvd : x.den ∣ d * x.num.natAbs := ⟨z.natAbs, by linarith⟩
  exact x.reduced.symm.dvd_of_dvd_mul_right hdvd

private lemma prime_dvd_den_mem_S_of_isSIntVec_aux {n : ℕ} {S : Finset ℕ} {y : Fin n → ℚ}
    (hy : IsSIntVec S y) (r : Fin n) {q : ℕ} (hq : q.Prime) (hdvd : q ∣ (y r).den) :
    q ∈ S := by
  rcases hy with ⟨d, _, hd_primes, hd_int⟩
  rcases hd_int r with ⟨z, hz⟩
  exact hd_primes q hq (dvd_trans hdvd (rat_den_dvd_of_mul_eq_int_aux (y r) d z hz))

private lemma padic_norm_p_inv_aux (p : ℕ) [Fact p.Prime] :
    ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  simp [Padic.norm_p]

private lemma padic_norm_nat_le_one_aux (q : ℕ) [Fact q.Prime] :
    ∀ m : ℕ, ‖(m : ℚ_[q])‖ ≤ 1
  | 0 => by simp
  | m + 1 => by
    rw [Nat.cast_succ]
    refine le_trans (IsUltrametricDist.norm_add_le_max (m : ℚ_[q]) 1) ?_
    exact max_le (padic_norm_nat_le_one_aux q m) (by simp)

private lemma padic_norm_int_le_one_aux (q : ℕ) [Fact q.Prime] (a : ℤ) :
    ‖(a : ℚ_[q])‖ ≤ 1 := by
  rcases Int.natAbs_eq a with h | h
  · rw [h, Int.cast_natCast]
    exact padic_norm_nat_le_one_aux q a.natAbs
  · rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
    exact padic_norm_nat_le_one_aux q a.natAbs

private lemma padic_norm_nat_of_not_dvd_aux (q : ℕ) [hq : Fact q.Prime]
    (m : ℕ) (hndvd : ¬ q ∣ m) :
    ‖(m : ℚ_[q])‖ = 1 := by
  have hcop : Nat.Coprime q m := hq.out.coprime_iff_not_dvd.mpr hndvd
  have hbez_int : (1 : ℤ) = (q : ℤ) * Nat.gcdA q m + (m : ℤ) * Nat.gcdB q m := by
    have h1 := Nat.gcd_eq_gcd_ab q m
    rw [hcop.gcd_eq_one] at h1
    simpa using h1
  have hbez : (1 : ℚ_[q]) = (q : ℚ_[q]) * (Nat.gcdA q m : ℚ_[q]) +
      (m : ℚ_[q]) * (Nat.gcdB q m : ℚ_[q]) := by
    have := congrArg (Int.cast : ℤ → ℚ_[q]) hbez_int
    simpa using this
  have hmax : (1 : ℝ) ≤ max ‖(q : ℚ_[q]) * (Nat.gcdA q m : ℚ_[q])‖
      ‖(m : ℚ_[q]) * (Nat.gcdB q m : ℚ_[q])‖ := by
    calc
      (1 : ℝ) = ‖(1 : ℚ_[q])‖ := by simp
      _ = ‖(q : ℚ_[q]) * (Nat.gcdA q m : ℚ_[q]) + (m : ℚ_[q]) * (Nat.gcdB q m : ℚ_[q])‖ := by
            rw [← hbez]
      _ ≤ max ‖(q : ℚ_[q]) * (Nat.gcdA q m : ℚ_[q])‖
            ‖(m : ℚ_[q]) * (Nat.gcdB q m : ℚ_[q])‖ :=
            IsUltrametricDist.norm_add_le_max _ _
  have hleft_lt : ‖(q : ℚ_[q]) * (Nat.gcdA q m : ℚ_[q])‖ < 1 := by
    rw [norm_mul, padic_norm_p_inv_aux q]
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.out.one_lt
    have hq_inv : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq1
    have hq0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
    calc
      (q : ℝ)⁻¹ * ‖(Nat.gcdA q m : ℚ_[q])‖ ≤ (q : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (padic_norm_int_le_one_aux q _) hq0
      _ = (q : ℝ)⁻¹ := mul_one _
      _ < 1 := hq_inv
  have hright_ge : (1 : ℝ) ≤ ‖(m : ℚ_[q]) * (Nat.gcdB q m : ℚ_[q])‖ := by
    rcases le_max_iff.mp hmax with h | h
    · exfalso; linarith
    · exact h
  have hm_ge : (1 : ℝ) ≤ ‖(m : ℚ_[q])‖ := by
    rw [norm_mul] at hright_ge
    calc
      (1 : ℝ) ≤ ‖(m : ℚ_[q])‖ * ‖(Nat.gcdB q m : ℚ_[q])‖ := hright_ge
      _ ≤ ‖(m : ℚ_[q])‖ * 1 :=
        mul_le_mul_of_nonneg_left (padic_norm_int_le_one_aux q _) (norm_nonneg _)
      _ = ‖(m : ℚ_[q])‖ := mul_one _
  exact le_antisymm (padic_norm_nat_le_one_aux q m) hm_ge

private lemma padic_norm_rat_gt_one_of_prime_dvd_den_aux (q : ℕ) [hq : Fact q.Prime]
    (x : ℚ) (hdvd : q ∣ x.den) :
    1 < ‖(x : ℚ_[q])‖ := by
  have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
  have hndvd_num : ¬ q ∣ x.num.natAbs := fun hnum =>
    hq.out.not_dvd_one (hcop ▸ Nat.dvd_gcd hnum hdvd)
  have hnorm_num : ‖(x.num : ℚ_[q])‖ = 1 := by
    rcases Int.natAbs_eq x.num with h | h
    · rw [h, Int.cast_natCast]
      exact padic_norm_nat_of_not_dvd_aux q x.num.natAbs hndvd_num
    · rw [h, Int.cast_neg, Int.cast_natCast, norm_neg]
      exact padic_norm_nat_of_not_dvd_aux q x.num.natAbs hndvd_num
  have hnorm_den : ‖(x.den : ℚ_[q])‖ ≤ (q : ℝ)⁻¹ := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.cast_mul, norm_mul, padic_norm_p_inv_aux q]
    have hq0 : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
    simpa using mul_le_mul_of_nonneg_left (padic_norm_nat_le_one_aux q t) hq0
  have hden_pos : 0 < ‖(x.den : ℚ_[q])‖ := by
    rw [norm_pos_iff, Nat.cast_ne_zero]
    exact x.den_pos.ne'
  have hcast : (x : ℚ_[q]) = (x.num : ℚ_[q]) / (x.den : ℚ_[q]) := by
    conv_lhs => rw [← Rat.num_div_den x]
    push_cast
    rfl
  rw [hcast, norm_div, hnorm_num, one_div]
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.out.one_lt
  exact one_lt_inv_iff₀.mpr ⟨hden_pos, lt_of_le_of_lt hnorm_den (inv_lt_one_of_one_lt₀ hq1)⟩

private lemma exists_prime_pow_ge_aux (p : ℕ) [hp : Fact p.Prime] (C : ℝ) :
    ∃ k : ℕ, C ≤ (p : ℝ) ^ k := by
  refine ⟨Nat.ceil C, ?_⟩
  have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
  have h2 : Nat.ceil C ≤ p ^ Nat.ceil C :=
    le_trans (Nat.lt_two_pow_self (n := Nat.ceil C)).le (Nat.pow_le_pow_left hp.out.two_le _)
  exact le_trans h1 (by exact_mod_cast h2)

/-! ### Properness of prefix span of a linearly independent family -/

private lemma span_prefix_ne_top_aux {n k : ℕ} (hkn : k < n)
    {v : Fin n → Fin n → ℚ} (hv : LinearIndependent ℚ v) :
    Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≠ ⊤ := by
  intro htop
  have hmem : v ⟨k, hkn⟩ ∈ Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) := by
    rw [htop]
    exact Submodule.mem_top
  let φ : (Fin k → ℚ) →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun c => ∑ j : Fin k, c j • v ⟨j.1, lt_trans j.2 hkn⟩
      map_add' := fun c1 c2 => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hspan_le : Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ LinearMap.range φ := by
    rw [Submodule.span_le]
    rintro y ⟨j, hj, rfl⟩
    refine ⟨Pi.single ⟨j.1, hj⟩ (1 : ℚ), ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    trans (∑ s : Fin k, if s = ⟨j.1, hj⟩ then v ⟨s.1, lt_trans s.2 hkn⟩ else 0)
    · refine Finset.sum_congr rfl (fun s _ => ?_)
      by_cases hs : s = ⟨j.1, hj⟩ <;> simp [Pi.single_apply, hs]
    · simp
  obtain ⟨c, hc⟩ := hspan_le hmem
  let g : Fin n → ℚ := fun r =>
    (if hr : r.1 < k then c ⟨r.1, hr⟩ else 0) - (if r = ⟨k, hkn⟩ then 1 else 0)
  have hsum1 :
      (∑ r : Fin n, (if hr : r.1 < k then c ⟨r.1, hr⟩ else 0) • v r) =
        ∑ j : Fin k, c j • v ⟨j.1, lt_trans j.2 hkn⟩ := by
    have hfilt :
        (∑ r : Fin n, (if hr : r.1 < k then c ⟨r.1, hr⟩ else 0) • v r) =
          ∑ r ∈ Finset.univ.filter (fun r : Fin n => r.1 < k),
            (if hr : r.1 < k then c ⟨r.1, hr⟩ else 0) • v r := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hr : r.1 < k <;> simp [hr]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun (j : Fin k) _ => (⟨j.1, lt_trans j.2 hkn⟩ : Fin n))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      (fun r hr => ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by simp [j.2])
  have hsum2 :
      (∑ r : Fin n, (if r = ⟨k, hkn⟩ then (1 : ℚ) else 0) • v r) = v ⟨k, hkn⟩ := by
    trans (∑ r : Fin n, if r = ⟨k, hkn⟩ then v r else 0)
    · refine Finset.sum_congr rfl (fun r _ => ?_)
      by_cases hr : r = ⟨k, hkn⟩ <;> simp [hr]
    · simp
  have hsum_zero : (∑ r : Fin n, g r • v r) = 0 := by
    simp only [g, sub_smul, Finset.sum_sub_distrib, hsum1, hsum2]
    have hc' : (∑ j : Fin k, c j • v ⟨j.1, lt_trans j.2 hkn⟩) = v ⟨k, hkn⟩ := hc
    rw [hc', sub_self]
  have hgk : g ⟨k, hkn⟩ = 0 := Fintype.linearIndependent_iff.mp hv g hsum_zero ⟨k, hkn⟩
  have hfalse : (-1 : ℚ) = 0 := by simpa [g] using hgk
  norm_num at hfalse

/-! ### Single-scale finiteness lemma -/

private lemma exists_single_scale_gap_subspaces_aux
    (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ) (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_tilde : Fin n → ℝ) (e_p : ℕ → Fin n → ℚ)
    (C0 : ℝ) (hC0 : 0 < C0) (Q : ℕ) :
    ∃ T_Q : Finset (Submodule ℚ (Fin n → ℚ)),
      (∀ V ∈ T_Q, V ≠ ⊤) ∧
      ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
        LinearIndependent ℚ v →
        (∀ j : Fin n, 0 < lam j) →
        (∏ j : Fin n, lam j ≤ C0) →
        (∀ j : Fin n, IsSIntVec S (v j)) →
        (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
        (∀ (p : ℕ) (hp : p ∈ S),
          haveI : Fact p.Prime := ⟨hS p hp⟩
          ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
        ∃ V ∈ T_Q, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V := by
  classical
  -- Step 1: Common `p`-adic clearing exponent `k_p` at each `p ∈ S`
  have hclear_p : ∀ p : ℕ, ∃ k_p : ℕ, ∀ (hp : p ∈ S) (y : Fin n → ℚ),
      (haveI : Fact p.Prime := ⟨hS p hp⟩
       ∀ i : Fin n, ‖(L_p p).mulVec (fun r => (y r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
      haveI : Fact p.Prime := ⟨hS p hp⟩
      ∀ r : Fin n, ‖((p ^ k_p : ℕ) : ℚ_[p]) * (y r : ℚ_[p])‖ ≤ 1 := by
    intro p
    by_cases hp : p ∈ S
    · haveI : Fact p.Prime := ⟨hS p hp⟩
      let C_p : ℝ := ∑ r : Fin n, ∑ i : Fin n, ‖(L_p p).adjugate r i‖ * (Q : ℝ) ^ (e_p p i : ℝ)
      obtain ⟨k_p, hk_p⟩ := exists_prime_pow_ge_aux p C_p
      refine ⟨k_p, fun _ y hy r => ?_⟩
      have hinv : (L_p p).adjugate.mulVec ((L_p p).mulVec (fun s => (y s : ℚ_[p]))) =
          fun s => (y s : ℚ_[p]) := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hL_p_det p hp, one_smul, Matrix.one_mulVec]
      have hr_eq : (y r : ℚ_[p]) =
          ∑ i : Fin n, (L_p p).adjugate r i * ((L_p p).mulVec (fun s => (y s : ℚ_[p])) i) := by
        simpa [Matrix.mulVec, dotProduct] using (congrFun hinv r).symm
      have hy_le_Cp : ‖(y r : ℚ_[p])‖ ≤ C_p := by
        calc
          ‖(y r : ℚ_[p])‖
              = ‖∑ i : Fin n, (L_p p).adjugate r i * ((L_p p).mulVec (fun s => (y s : ℚ_[p])) i)‖ := by
                  rw [hr_eq]
          _ ≤ ∑ i : Fin n, ‖(L_p p).adjugate r i * ((L_p p).mulVec (fun s => (y s : ℚ_[p])) i)‖ :=
                norm_sum_le _ _
          _ = ∑ i : Fin n, ‖(L_p p).adjugate r i‖ * ‖(L_p p).mulVec (fun s => (y s : ℚ_[p])) i‖ := by
                refine Finset.sum_congr rfl (fun i _ => norm_mul _ _)
          _ ≤ ∑ i : Fin n, ‖(L_p p).adjugate r i‖ * (Q : ℝ) ^ (e_p p i : ℝ) := by
                refine Finset.sum_le_sum (fun i _ =>
                  mul_le_mul_of_nonneg_left (hy i) (norm_nonneg _))
          _ ≤ C_p :=
                Finset.single_le_sum
                  (f := fun s => ∑ i : Fin n, ‖(L_p p).adjugate s i‖ * (Q : ℝ) ^ (e_p p i : ℝ))
                  (fun s _ => Finset.sum_nonneg (fun i _ =>
                    mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg Q) _)))
                  (Finset.mem_univ r)
      have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k_p := pow_pos (Nat.cast_pos.mpr (hS p hp).pos) k_p
      rw [Nat.cast_pow, norm_mul, norm_pow, padic_norm_p_inv_aux p, inv_pow]
      calc
        ((p : ℝ) ^ k_p)⁻¹ * ‖(y r : ℚ_[p])‖ ≤ ((p : ℝ) ^ k_p)⁻¹ * (p : ℝ) ^ k_p :=
          mul_le_mul_of_nonneg_left (le_trans hy_le_Cp hk_p) (inv_nonneg.mpr hpk_pos.le)
        _ = 1 := inv_mul_cancel₀ hpk_pos.ne'
    · exact ⟨0, fun hp' => (hp hp').elim⟩
  choose k_p hk_p using hclear_p
  let D : ℕ := ∏ p ∈ S, p ^ k_p p
  have hD_pos : 0 < D := Finset.prod_pos (fun p hp => pow_pos (hS p hp).pos _)
  have hD_pos_R : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hD_ne_Q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  -- Step 2: Uniform constants `M_inf`, `c_low`, `lam_max`, and integer box bound `B`
  let M_inf : ℝ := 1 + ∑ r : Fin n, ∑ i : Fin n, |L_inf.adjugate r i| * (Q : ℝ) ^ (e_tilde i)
  have hMinf_pos : 0 < M_inf := by
    have hsum_nonneg :
        0 ≤ ∑ r : Fin n, ∑ i : Fin n, |L_inf.adjugate r i| * (Q : ℝ) ^ (e_tilde i) :=
      Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun i _ =>
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg Q) _)))
    linarith
  let c_low : ℝ := 1 / ((D : ℝ) * M_inf)
  have hclow_pos : 0 < c_low := div_pos one_pos (mul_pos hD_pos_R hMinf_pos)
  let lam_max : ℝ := C0 / c_low ^ (n - 1)
  let B : ℤ := (Nat.ceil ((D : ℝ) * (lam_max * M_inf)) : ℤ)
  -- Step 3: Finite pool of candidate vectors and proper subspaces
  let box : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ : Fin n => Finset.Icc (-B) B)
  let vecs : Finset (Fin n → ℚ) := box.image (fun z r => (D : ℚ)⁻¹ * (z r : ℚ))
  let T_Q : Finset (Submodule ℚ (Fin n → ℚ)) :=
    (vecs.powerset.image (fun (A : Finset (Fin n → ℚ)) => Submodule.span ℚ (A : Set (Fin n → ℚ)))).filter
      (fun V => V ≠ ⊤)
  refine ⟨T_Q, fun V hV => (Finset.mem_filter.mp hV).2, ?_⟩
  intro v lam k hk1 hkn hv_ind hlam_pos hprod_le hv_sint hv_inf hv_padic
  -- Step 4: Every `D • v j` has integer coordinates
  have hD_int : ∀ j r : Fin n, ∃ z : ℤ, (D : ℚ) * v j r = (z : ℚ) := by
    intro j r
    set w : ℚ := (D : ℚ) * v j r
    have hw_den_one : w.den = 1 := by
      by_contra hden_ne
      obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hden_ne
      have hw_den_dvd : w.den ∣ (v j r).den := by
        have hv_mul : v j r * ((v j r).den : ℚ) = ((v j r).num : ℚ) := Rat.mul_den_eq_num (v j r)
        have hmul : ((v j r).den : ℚ) * w = (((D : ℤ) * (v j r).num : ℤ) : ℚ) := by
          push_cast
          calc
            ((v j r).den : ℚ) * ((D : ℚ) * v j r) = (D : ℚ) * (v j r * ((v j r).den : ℚ)) := by ring
            _ = (D : ℚ) * ((v j r).num : ℚ) := by rw [hv_mul]
        exact rat_den_dvd_of_mul_eq_int_aux w (v j r).den ((D : ℤ) * (v j r).num) hmul
      have hqS : q ∈ S :=
        prime_dvd_den_mem_S_of_isSIntVec_aux (hv_sint j) r hq_prime (dvd_trans hq_dvd hw_den_dvd)
      haveI : Fact q.Prime := ⟨hq_prime⟩
      have hgt : 1 < ‖(w : ℚ_[q])‖ :=
        padic_norm_rat_gt_one_of_prime_dvd_den_aux q w hq_dvd
      have hle : ‖(w : ℚ_[q])‖ ≤ 1 := by
        have hdvdD : q ^ k_p q ∣ D := Finset.dvd_prod_of_mem (fun p => p ^ k_p p) hqS
        obtain ⟨t, ht⟩ := hdvdD
        have h1 : ‖((q ^ k_p q : ℕ) : ℚ_[q]) * (v j r : ℚ_[q])‖ ≤ 1 :=
          hk_p q hqS (v j) (hv_padic q hqS j) r
        have hw_cast : (w : ℚ_[q]) = (t : ℚ_[q]) * (((q ^ k_p q : ℕ) : ℚ_[q]) * (v j r : ℚ_[q])) := by
          simp only [w, ht, Rat.cast_mul, Rat.cast_natCast, Nat.cast_mul]
          ring
        rw [hw_cast, norm_mul]
        calc
          ‖(t : ℚ_[q])‖ * ‖((q ^ k_p q : ℕ) : ℚ_[q]) * (v j r : ℚ_[q])‖
              ≤ 1 * 1 := mul_le_mul (padic_norm_nat_le_one_aux q t) h1 (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact not_lt_of_ge hle hgt
    refine ⟨w.num, ?_⟩
    calc
      (D : ℚ) * v j r = w := rfl
      _ = (w.num : ℚ) / (w.den : ℚ) := (Rat.num_div_den w).symm
      _ = (w.num : ℚ) := by rw [hw_den_one]; simp
  -- Step 5: Archimedean inversion bound `|(v j r : ℝ)| ≤ lam j * M_inf`
  have h_inf_bound : ∀ j r : Fin n, |(v j r : ℝ)| ≤ lam j * M_inf := by
    intro j r
    have hinv : L_inf.adjugate.mulVec (L_inf.mulVec (fun s => (v j s : ℝ))) =
        fun s => (v j s : ℝ) := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hL_inf_det, one_smul, Matrix.one_mulVec]
    have hr_eq : (v j r : ℝ) =
        ∑ i : Fin n, L_inf.adjugate r i * (L_inf.mulVec (fun s => (v j s : ℝ)) i) := by
      simpa [Matrix.mulVec, dotProduct] using (congrFun hinv r).symm
    have hsum_le : (∑ i : Fin n, |L_inf.adjugate r i| * (Q : ℝ) ^ (e_tilde i)) ≤ M_inf := by
      have h1 : (∑ i : Fin n, |L_inf.adjugate r i| * (Q : ℝ) ^ (e_tilde i)) ≤
          ∑ s : Fin n, ∑ i : Fin n, |L_inf.adjugate s i| * (Q : ℝ) ^ (e_tilde i) :=
        Finset.single_le_sum
          (f := fun s => ∑ i : Fin n, |L_inf.adjugate s i| * (Q : ℝ) ^ (e_tilde i))
          (fun s _ => Finset.sum_nonneg (fun i _ =>
            mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg Q) _)))
          (Finset.mem_univ r)
      linarith
    calc
      |(v j r : ℝ)|
          = |∑ i : Fin n, L_inf.adjugate r i * (L_inf.mulVec (fun s => (v j s : ℝ)) i)| := by
              rw [hr_eq]
      _ ≤ ∑ i : Fin n, |L_inf.adjugate r i * (L_inf.mulVec (fun s => (v j s : ℝ)) i)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |L_inf.adjugate r i| * |L_inf.mulVec (fun s => (v j s : ℝ)) i| := by
            refine Finset.sum_congr rfl (fun i _ => abs_mul _ _)
      _ ≤ ∑ i : Fin n, |L_inf.adjugate r i| * (lam j * (Q : ℝ) ^ (e_tilde i)) := by
            refine Finset.sum_le_sum (fun i _ =>
              mul_le_mul_of_nonneg_left (hv_inf j i) (abs_nonneg _))
      _ = lam j * ∑ i : Fin n, |L_inf.adjugate r i| * (Q : ℝ) ^ (e_tilde i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => by ring)
      _ ≤ lam j * M_inf := mul_le_mul_of_nonneg_left hsum_le (hlam_pos j).le
  -- Step 6: Uniform lower and upper bounds on every `lam j`
  have hlam_ge_low : ∀ j : Fin n, c_low ≤ lam j := by
    intro j
    have hvj_ne : v j ≠ 0 := hv_ind.ne_zero j
    obtain ⟨r0, hr0_ne⟩ := Function.ne_iff.mp hvj_ne
    obtain ⟨z0, hz0⟩ := hD_int j r0
    have hz0_ne : z0 ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hz0
      exact mul_ne_zero hD_ne_Q hr0_ne hz0
    have hz0_ge_one : (1 : ℝ) ≤ |(z0 : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |z0| := by
        rcases lt_or_gt_of_ne hz0_ne with h | h
        · rw [abs_of_neg h]; omega
        · rw [abs_of_pos h]; omega
      exact_mod_cast h1
    have hmul_R : (D : ℝ) * |(v j r0 : ℝ)| = |(z0 : ℝ)| := by
      have hq : (D : ℝ) * (v j r0 : ℝ) = (z0 : ℝ) := by
        have := congrArg (Rat.cast : ℚ → ℝ) hz0
        simpa using this
      rw [← abs_of_pos hD_pos_R, ← abs_mul, hq]
    have hvj_le : |(v j r0 : ℝ)| ≤ lam j * M_inf := h_inf_bound j r0
    have hprod_ge : (1 : ℝ) ≤ (D : ℝ) * (lam j * M_inf) := by
      have hmul := mul_le_mul_of_nonneg_left hvj_le hD_pos_R.le
      linarith
    exact (div_le_iff₀ (mul_pos hD_pos_R hMinf_pos)).mpr (by
      have heq : lam j * ((D : ℝ) * M_inf) = (D : ℝ) * (lam j * M_inf) := by ring
      linarith)
  have hlam_le_max : ∀ j : Fin n, lam j ≤ lam_max := by
    intro j
    have hcard : (Finset.univ.erase j : Finset (Fin n)).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hprod_erase : c_low ^ (n - 1) ≤ ∏ l ∈ Finset.univ.erase j, lam l := by
      calc
        c_low ^ (n - 1) = ∏ _l ∈ Finset.univ.erase j, c_low := by
              rw [Finset.prod_const, hcard]
        _ ≤ ∏ l ∈ Finset.univ.erase j, lam l :=
              Finset.prod_le_prod (fun _ _ => hclow_pos.le) (fun l _ => hlam_ge_low l)
    have hmul_le : lam j * c_low ^ (n - 1) ≤ C0 := by
      calc
        lam j * c_low ^ (n - 1)
            ≤ lam j * ∏ l ∈ Finset.univ.erase j, lam l :=
              mul_le_mul_of_nonneg_left hprod_erase (hlam_pos j).le
        _ = ∏ l : Fin n, lam l := Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ j)
        _ ≤ C0 := hprod_le
    exact (le_div_iff₀ (pow_pos hclow_pos (n - 1))).mpr hmul_le
  -- Step 7: Every `v j` belongs to `vecs`, so `span {v j | j < k} ∈ T_Q`
  have hv_mem_vecs : ∀ j : Fin n, v j ∈ vecs := by
    intro j
    choose z hz using hD_int j
    refine Finset.mem_image.mpr ⟨z, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro r
      rw [Finset.mem_Icc]
      have habs_R : |(z r : ℝ)| ≤ (B : ℝ) := by
        have hq : (D : ℝ) * (v j r : ℝ) = (z r : ℝ) := by
          have := congrArg (Rat.cast : ℚ → ℝ) (hz r)
          simpa using this
        have h1 : |(z r : ℝ)| = (D : ℝ) * |(v j r : ℝ)| := by
          rw [← hq, abs_mul, abs_of_pos hD_pos_R]
        calc
          |(z r : ℝ)| = (D : ℝ) * |(v j r : ℝ)| := h1
          _ ≤ (D : ℝ) * (lam j * M_inf) := mul_le_mul_of_nonneg_left (h_inf_bound j r) hD_pos_R.le
          _ ≤ (D : ℝ) * (lam_max * M_inf) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hlam_le_max j) hMinf_pos.le) hD_pos_R.le
          _ ≤ (B : ℝ) := by simpa [B] using Nat.le_ceil ((D : ℝ) * (lam_max * M_inf))
      have habs_Z : |z r| ≤ B := by exact_mod_cast habs_R
      exact abs_le.mp habs_Z
    · ext r
      rw [← hz r, inv_mul_cancel_left₀ hD_ne_Q]
  let idxSet : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.1 < k)
  let A : Finset (Fin n → ℚ) := idxSet.image v
  have hA_sub : A ⊆ vecs := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    exact hv_mem_vecs j
  have hA_coe : (A : Set (Fin n → ℚ)) = v '' {j : Fin n | j.1 < k} := by
    ext y
    simp [A, idxSet]
  refine ⟨Submodule.span ℚ (v '' {j : Fin n | j.1 < k}), ?_, le_rfl⟩
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr hA_sub, by rw [hA_coe]⟩,
    span_prefix_ne_top_aux hkn hv_ind⟩

/-! ### Top-level target theorem -/

theorem bounded_scale_gap_subspaces_finite_proof
    (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (H1 Q_max : ℕ) (hH1 : 2 ≤ H1)
    (C0 c1 δ1 : ℝ) (hC0 : 0 < C0) (hc1 : 0 < c1) (hδ1 : 0 < δ1) :
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
    ∃ (T_small : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T_small, V ≠ ⊤) ∧
      ∀ (Q : ℕ), H1 ≤ Q → Q < Q_max →
        ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v →
          (∀ j : Fin n, 0 < lam j) →
          Monotone lam →
          (∏ j : Fin n, lam j ≤ C0) →
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) →
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
          (∀ j : Fin n, SubspaceTheorem.IsSIntVec S (v j)) →
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
          ∃ V ∈ T_small, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V := by
  classical
  intro e_tilde
  choose T_Q hT_Q_prop hT_Q_cov using fun Q : ℕ =>
    exists_single_scale_gap_subspaces_aux n hn S hS L_inf hL_inf_det L_p hL_p_det
      e_tilde e_p C0 hC0 Q
  refine ⟨(Finset.Ico H1 Q_max).biUnion T_Q, ?_, ?_⟩
  · intro V hV
    rcases Finset.mem_biUnion.mp hV with ⟨Q, _, hVQ⟩
    exact hT_Q_prop Q V hVQ
  · intro Q hQ1 hQ2 v lam k hk1 hkn hv_ind hlam_pos _ hprod_le _ _ hv_sint hv_inf hv_padic
    obtain ⟨V, hVQ, hle⟩ :=
      hT_Q_cov Q v lam k hk1 hkn hv_ind hlam_pos hprod_le hv_sint hv_inf hv_padic
    exact ⟨V, Finset.mem_biUnion.mpr ⟨Q, Finset.mem_Ico.mpr ⟨hQ1, hQ2⟩, hVQ⟩, hle⟩

end SubspaceTheorem

theorem solution
    (n : ℕ) (hn : 2 ≤ n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L_inf : Matrix (Fin n) (Fin n) ℝ)
    (hL_inf_det : L_inf.det = 1)
    (L_p : ∀ p : ℕ, [Fact p.Prime] → Matrix (Fin n) (Fin n) ℚ_[p])
    (hL_p_det : ∀ (p : ℕ) [Fact p.Prime], p ∈ S → (L_p p).det = 1)
    (e_inf : Fin n → ℚ) (e_p : ℕ → Fin n → ℚ)
    (η : ℚ) (hη : 0 < η)
    (hsum : (∑ i : Fin n, e_inf i) + (∑ p ∈ S, ∑ i : Fin n, e_p p i) ≤ -η)
    (H1 Q_max : ℕ) (hH1 : 2 ≤ H1)
    (C0 c1 δ1 : ℝ) (hC0 : 0 < C0) (hc1 : 0 < c1) (hδ1 : 0 < δ1) :
    let e_tilde : Fin n → ℝ := fun i =>
      (e_inf i : ℝ) + (-(((∑ i : Fin n, e_inf i) + ∑ p ∈ S, ∑ i : Fin n, e_p p i : ℚ) : ℝ)) / (n : ℝ)
    ∃ (T_small : Finset (Submodule ℚ (Fin n → ℚ))),
      (∀ V ∈ T_small, V ≠ ⊤) ∧
      ∀ (Q : ℕ), H1 ≤ Q → Q < Q_max →
        ∀ (v : Fin n → Fin n → ℚ) (lam : Fin n → ℝ) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k < n),
          LinearIndependent ℚ v →
          (∀ j : Fin n, 0 < lam j) →
          Monotone lam →
          (∏ j : Fin n, lam j ≤ C0) →
          ((Q : ℝ) ^ (-(η : ℝ) / (n : ℝ)) < lam ⟨k, hkn⟩) →
          (c1 * (Q : ℝ) ^ δ1 ≤ lam ⟨k, hkn⟩ / lam ⟨k - 1, by omega⟩) →
          (∀ j : Fin n, SubspaceTheorem.IsSIntVec S (v j)) →
          (∀ j i : Fin n, |L_inf.mulVec (fun r => (v j r : ℝ)) i| ≤ lam j * (Q : ℝ) ^ (e_tilde i)) →
          (∀ (p : ℕ) (hp : p ∈ S),
            haveI : Fact p.Prime := ⟨hS p hp⟩
            ∀ j i : Fin n, ‖(L_p p).mulVec (fun r => (v j r : ℚ_[p])) i‖ ≤ (Q : ℝ) ^ (e_p p i : ℝ)) →
          ∃ V ∈ T_small, Submodule.span ℚ (v '' {j : Fin n | j.1 < k}) ≤ V := by
  exact SubspaceTheorem.bounded_scale_gap_subspaces_finite_proof n hn S hS L_inf hL_inf_det
    L_p hL_p_det e_inf e_p η hη hsum H1 Q_max hH1 C0 c1 δ1 hC0 hc1 hδ1
