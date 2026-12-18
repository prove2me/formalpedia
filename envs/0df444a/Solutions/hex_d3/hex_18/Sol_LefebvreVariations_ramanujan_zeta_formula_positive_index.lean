-- Prove2me | solution 1 for LefebvreVariations.ramanujan_zeta_formula_positive_index
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T05:58:41.609507+00:00
-- url     : https://prove2.me/submissions/b6142328-1f90-446e-807c-d113b32bdd88

import Mathlib

set_option autoImplicit false

open Real

-- Evaluate the cotangent expansion at -it/π, then divide by 2πi.
open Complex in
private lemma coth_sum {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => t / (t ^ 2 + π ^ 2 * ((m : ℝ) + 1) ^ 2))
      (1 / 2 + 1 / (Real.exp (2 * t) - 1) - 1 / (2 * t)) := by
  let z := ((-(t / π) : ℝ) : ℂ) * I
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : z ∈ integerComplement := by
    rw [mem_integerComplement_iff]
    rintro ⟨m, hm⟩
    have h := congrArg Complex.im hm
    simp only [intCast_im, z, mul_I_im, ofReal_re] at h
    exact (neg_lt_zero.mpr (div_pos ht Real.pi_pos)).ne h.symm
  have h : HasSum (cotTerm z) (π * cot (π * z) - 1 / z) :=
    (summable_cotTerm hz).hasSum_iff_tendsto_nat.mpr (tendsto_logDeriv_euler_cot_sub hz)
  have hzI : z * (2 * π * I) = 2 * (t : ℂ) := by
    dsimp [z]
    push_cast
    rw [mul_mul_mul_comm, I_mul_I]
    field_simp
  have he : Complex.exp (2 * π * I * z) = ↑(Real.exp (2 * t)) := by
    rw [ofReal_exp, mul_comm _ z, hzI, ofReal_mul, ofReal_ofNat]
  have hval : (π * cot (π * z) - 1 / z) / (2 * π * I) =
      ↑(1 / 2 + 1 / (Real.exp (2 * t) - 1) - 1 / (2 * t) : ℝ) := by
    rw [sub_div, div_div, hzI, Complex.cot_pi_eq_exp_ratio, he]
    have hlt : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by positivity)
    generalize Real.exp (2 * t) = e at hlt ⊢
    push_cast
    congr 1
    rw [← mul_div_assoc, div_div,
      show I * (1 - (e : ℂ)) * (2 * π * I) = π * (2 * ((e : ℂ) - 1)) by
        linear_combination (2 * π * (1 - (e : ℂ))) * I_sq,
      mul_div_mul_left _ _ hp]
    have hne : (e : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
    field_simp
    ring
  apply Complex.hasSum_ofReal.mp
  rw [← hval]
  refine (h.div_const _).congr_fun fun m => ?_
  have hz2 : z ^ 2 = -(t : ℂ) ^ 2 / π ^ 2 := by
    simp [z, mul_pow, I_sq, div_pow, neg_div]
  have hdiv : 2 * z / (2 * π * I) = -(t : ℂ) / π ^ 2 := by
    dsimp [z]
    push_cast
    field_simp [I_ne_zero]
  push_cast
  rw [cotTerm_identity hz, ← sq_sub_sq, ← mul_div_assoc, mul_one, div_right_comm, hdiv, hz2,
    show -(t : ℂ) ^ 2 / π ^ 2 - (m + 1 : ℂ) ^ 2 =
      -(((t : ℂ) ^ 2 + π ^ 2 * (m + 1 : ℂ) ^ 2) / π ^ 2) by field_simp; ring,
    neg_div, neg_div_neg_eq, div_div_div_cancel_right₀ (pow_ne_zero 2 hp)]

private lemma shift_power_sum {p : ℕ} {s : ℝ} (hp : p ≠ 0)
    (h : HasSum (fun k : ℕ => 1 / (k : ℝ) ^ p) s) :
    HasSum (fun k : ℕ => (((k : ℝ) + 1) ^ p)⁻¹) s := by
  simpa [hp] using (hasSum_nat_add_iff' 1).mpr h

private lemma zeta_power_sum {p : ℕ} (hp : 1 < p) :
    HasSum (fun k : ℕ => (((k : ℝ) + 1) ^ p)⁻¹) (riemannZeta p).re := by
  have hz : riemannZeta p = ↑(∑' k : ℕ, 1 / (k : ℝ) ^ p) := by
    rw [zeta_nat_eq_tsum_of_gt_one hp, Complex.ofReal_tsum]
    push_cast
    rfl
  rw [hz, Complex.ofReal_re]
  exact shift_power_sum (by omega) (Real.summable_one_div_nat_pow.mpr hp).hasSum

private noncomputable def invQuad (c : ℝ) (k : ℕ) : ℝ :=
  (c * ((k : ℝ) + 1) ^ 2)⁻¹

-- At j = 0 this gives -1/2, which will account for the two boundary terms.
private noncomputable def eulerCoeff (d : ℝ) (j : ℕ) : ℝ :=
  -(2 : ℝ) ^ (2 * j) * d ^ j * (bernoulli (2 * j) : ℝ) / (2 * j).factorial / 2

private lemma even_power_sum {c d : ℝ} (hcd : c * d = -π ^ 2) {j : ℕ} (hj : 0 < j) :
    HasSum (fun k => invQuad c k ^ j) (eulerCoeff d j) := by
  have hc : c ≠ 0 := (mul_ne_zero_iff.mp (hcd ▸ neg_ne_zero.mpr
    (pow_ne_zero 2 Real.pi_ne_zero) : c * d ≠ 0)).1
  have hpow : (2 : ℝ) ^ (2 * j - 1) = 2 ^ (2 * j) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), ← pow_succ,
      Nat.sub_add_cancel (by omega)]
  have hd : d ^ j = (-1 : ℝ) ^ j * π ^ (2 * j) * (c ^ j)⁻¹ := by
    rw [pow_mul, ← mul_pow, neg_one_mul, ← hcd, mul_pow]
    field_simp
  convert! (shift_power_sum (by omega) (hasSum_zeta_nat hj.ne')).mul_left (c ^ j)⁻¹ using 1
  · funext k
    rw [invQuad, inv_pow, mul_pow, mul_inv, pow_mul]
  · rw [eulerCoeff, hd, hpow, pow_succ (-1 : ℝ)]
    ring

private lemma row_sum {a b c r : ℝ} (ha : 0 < a) (hab : a * b = π ^ 2)
    (hc : c ≠ 0) (hr : 0 < r) (n : ℕ) :
    HasSum (fun j : ℕ => ((c * r ^ 2)⁻¹) ^ n / (a * r ^ 2 + b * ((j : ℝ) + 1) ^ 2))
      ((c ^ n)⁻¹ * ((r ^ (2 * n + 1))⁻¹ / 2 +
        (r ^ (2 * n + 1))⁻¹ / (Real.exp (2 * a * r) - 1)) -
        c / a / 2 * ((c * r ^ 2)⁻¹) ^ (n + 1)) := by
  convert! (coth_sum (mul_pos ha hr)).mul_left (((c * r ^ 2)⁻¹) ^ n / r) using 1
  · funext j
    rw [← hab, show (a * r) ^ 2 + a * b * ((j : ℝ) + 1) ^ 2 =
      a * (a * r ^ 2 + b * ((j : ℝ) + 1) ^ 2) by ring]
    field_simp
  · rw [← mul_assoc (2 : ℝ) a r, pow_succ r, pow_mul, pow_succ ((c * r ^ 2)⁻¹),
      inv_pow, mul_pow]
    have he : 0 < Real.exp (2 * a * r) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    field_simp

private lemma kernel_summable {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = π ^ 2) (hcd : c * d = -π ^ 2) {n : ℕ} (hn : 0 < n) :
    Summable (fun p : ℕ × ℕ => invQuad c p.1 ^ n /
      (a * ((p.1 : ℝ) + 1) ^ 2 + b * ((p.2 : ℝ) + 1) ^ 2)) := by
  have h₁ := even_power_sum hcd hn
  have h₂ := even_power_sum (show b * -a = -π ^ 2 by rw [mul_neg, mul_comm, hab])
    (show 0 < 1 by decide)
  simp only [pow_one] at h₂
  apply (h₁.summable.norm.mul_norm h₂.summable.norm).of_norm_bounded
  rintro ⟨k, j⟩
  dsimp only
  rw [norm_div, norm_mul, show invQuad b j = (b * ((j : ℝ) + 1) ^ 2)⁻¹ from rfl,
    norm_inv, ← div_eq_mul_inv,
    Real.norm_of_nonneg (by positivity : 0 ≤ a * ((k : ℝ) + 1) ^ 2 + b * ((j : ℝ) + 1) ^ 2),
    Real.norm_of_nonneg (by positivity : 0 ≤ b * ((j : ℝ) + 1) ^ 2)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (le_add_of_nonneg_left (by positivity))

-- Keep the scale c signed so that the second expansion uses c = -β.
private lemma lambert_expansion {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a * b = π ^ 2) (hc : c ≠ 0) (hcd : c * d = -π ^ 2) {n : ℕ} (hn : 0 < n) :
    ∃ S : ℝ, HasSum (fun k : ℕ => (((k : ℝ) + 1) ^ (2 * n + 1))⁻¹ /
        (Real.exp (2 * a * ((k : ℝ) + 1)) - 1)) S ∧
      HasSum (fun p : ℕ × ℕ => invQuad c p.1 ^ n /
        (a * ((p.1 : ℝ) + 1) ^ 2 + b * ((p.2 : ℝ) + 1) ^ 2))
        ((c ^ n)⁻¹ * ((riemannZeta (↑(2 * n + 1 : ℕ))).re / 2 + S) -
          c / a / 2 * eulerCoeff d (n + 1)) := by
  obtain ⟨D, hD⟩ := kernel_summable ha hb hab hcd hn
  have hrows := hD.prod_fiberwise (g := fun k : ℕ =>
    (c ^ n)⁻¹ * ((((k : ℝ) + 1) ^ (2 * n + 1))⁻¹ / 2 +
      (((k : ℝ) + 1) ^ (2 * n + 1))⁻¹ / (Real.exp (2 * a * (k + 1)) - 1)) -
        c / a / 2 * invQuad c k ^ (n + 1))
    (fun k => row_sum (r := (k : ℝ) + 1) ha hab hc (by positivity) n)
  have hz := (zeta_power_sum (show 1 < 2 * n + 1 by omega)).div_const 2
  have hend := (even_power_sum hcd (Nat.succ_pos n)).mul_left (c / a / 2)
  have hS := (((hrows.add hend).mul_left (c ^ n)).sub hz)
  refine ⟨_, hS.congr_fun fun k => ?_, ?_⟩
  · rw [sub_add_cancel, mul_inv_cancel_left₀ (pow_ne_zero n hc), add_sub_cancel_left]
  · rw [add_sub_cancel, inv_mul_cancel_left₀ (pow_ne_zero n hc), add_sub_cancel_right]
    exact hD

private lemma kernel_difference {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    (-y)⁻¹ ^ n / (x + y) - x⁻¹ ^ n / (x + y) =
      ∑ k ∈ Finset.range n, x⁻¹ ^ (k + 1) * (-y)⁻¹ ^ (n - k) := by
  have h : (x⁻¹ - (-y)⁻¹) = -(x + y) * (x⁻¹ * (-y)⁻¹) := by
    field_simp
    ring
  rw [← sub_div, ← neg_sub, ← geom_sum₂_mul, h]
  rw [show ∀ u : ℝ, -(u * (-(x + y) * (x⁻¹ * (-y)⁻¹))) / (x + y) =
      u * (x⁻¹ * (-y)⁻¹) by intro u; field_simp, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mul_mul_mul_comm, ← pow_succ, ← pow_succ]
  rw [Finset.mem_range] at hk
  rw [show n - 1 - k + 1 = n - k by omega]

private lemma product_sum {f g : ℕ → ℕ → ℝ} {A B : ℕ → ℝ}
    (hf : ∀ j, 0 < j → HasSum (f j) (A j)) (hg : ∀ j, 0 < j → HasSum (g j) (B j)) (n : ℕ) :
    HasSum (fun p : ℕ × ℕ => ∑ k ∈ Finset.range n, f (k + 1) p.1 * g (n - k) p.2)
      (∑ k ∈ Finset.range n, A (k + 1) * B (n - k)) := by
  refine hasSum_sum (s := Finset.range n)
    (f := fun k (p : ℕ × ℕ) => f (k + 1) p.1 * g (n - k) p.2)
    (a := fun k => A (k + 1) * B (n - k)) ?_
  intro k hk
  have h₁ := hf (k + 1) (by omega)
  have h₂ := hg (n - k) (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))
  exact h₁.mul h₂ (summable_mul_of_summable_norm h₁.summable.norm h₂.summable.norm)

private lemma euler_product (a b : ℝ) {n k l : ℕ} (h : k + l = n + 1) :
    eulerCoeff (-b) k * eulerCoeff a l =
      (2 : ℝ) ^ (2 * n) * ((-1 : ℝ) ^ k * (bernoulli (2 * k) : ℝ) /
        (2 * k).factorial * (bernoulli (2 * l) : ℝ) / (2 * l).factorial * a ^ l * b ^ k) := by
  have hp : (2 : ℝ) ^ (2 * k) * 2 ^ (2 * l) / 4 = 2 ^ (2 * n) := by
    rw [← pow_add, show 2 * k + 2 * l = 2 * n + 2 by omega, pow_add]
    ring
  rw [eulerCoeff, eulerCoeff, neg_pow b, ← hp]
  ring

theorem solution(α β : ℝ) (n : ℤ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β = Real.pi ^ 2) (hn : 0 < n) :
    ∃ S T : ℝ,
      HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 * n + 1)) /
        (Real.exp (2 * α * ((k : ℝ) + 1)) - 1)) S ∧
      HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ (-(2 * n + 1)) /
        (Real.exp (2 * β * ((k : ℝ) + 1)) - 1)) T ∧
      α ^ (-n) * ((riemannZeta (2 * (n : ℂ) + 1)).re / 2 + S) =
        (-β) ^ (-n) * ((riemannZeta (2 * (n : ℂ) + 1)).re / 2 + T)
          - (2 : ℝ) ^ (2 * n) * ∑ k ∈ Finset.range (n + 2).toNat,
              (-1 : ℝ) ^ k * (bernoulli (2 * k) : ℝ) / (Nat.factorial (2 * k) : ℝ) *
                (bernoulli (2 * n + 2 - 2 * (k : ℤ)).toNat : ℝ) /
                (Nat.factorial (2 * n + 2 - 2 * (k : ℤ)).toNat : ℝ) *
                α ^ (n + 1 - (k : ℤ)) * β ^ k := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
  have hm : 0 < m := by omega
  obtain ⟨S, hS, hA⟩ := lambert_expansion hα hβ hαβ hα.ne'
    (show α * -β = -π ^ 2 by rw [mul_neg, hαβ]) hm
  obtain ⟨T, hT, hB⟩ := lambert_expansion hβ hα ((mul_comm β α).trans hαβ)
    (neg_ne_zero.mpr hβ.ne') (show -β * α = -π ^ 2 by rw [neg_mul, mul_comm, hαβ]) hm
  have hz : 2 * ((m : ℤ) : ℂ) + 1 = ((2 * m + 1 : ℕ) : ℂ) := by push_cast; rfl
  simp only [hz, zpow_neg,
    show 2 * (m : ℤ) = ↑(2 * m : ℕ) by omega, zpow_natCast,
    show ((m : ℤ) + 2).toNat = m + 2 by omega]
  refine ⟨S, T, hS, hT, ?_⟩
  have hdiff := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hB).sub hA
  have hprod := product_sum (f := fun j i => invQuad α i ^ j)
    (g := fun j i => invQuad (-β) i ^ j) (A := eulerCoeff (-β)) (B := eulerCoeff α)
    (fun _ => even_power_sum (by rw [mul_neg, hαβ]))
    (fun _ => even_power_sum (by rw [neg_mul, mul_comm, hαβ])) m
  have heq := hdiff.unique (hprod.congr_fun (fun p => by
    rcases p with ⟨i, j⟩
    dsimp [invQuad]
    rw [neg_mul, add_comm (β * ((j : ℝ) + 1) ^ 2)]
    exact kernel_difference (by positivity) (by positivity) m))
  rw [neg_div, div_self hβ.ne', div_self hα.ne'] at heq
  calc
    _ = ((-β) ^ m)⁻¹ * ((riemannZeta (↑(2 * m + 1 : ℕ))).re / 2 + T) -
        ∑ k ∈ Finset.range (m + 2), eulerCoeff (-β) k * eulerCoeff α (m + 1 - k) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hzero (t : ℝ) : eulerCoeff t 0 = -1 / 2 := by simp [eulerCoeff]
      simp only [Nat.add_sub_add_right, Nat.sub_zero, Nat.sub_self, hzero]
      linear_combination -heq
    _ = _ := by
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show ((↑(2 * m : ℕ) : ℤ) + 2 - 2 * (k : ℤ)).toNat = 2 * (m + 1 - k) by omega,
        show (m : ℤ) + 1 - (k : ℤ) = ↑(m + 1 - k : ℕ) by omega, zpow_natCast]
      exact euler_product α β (by omega)
