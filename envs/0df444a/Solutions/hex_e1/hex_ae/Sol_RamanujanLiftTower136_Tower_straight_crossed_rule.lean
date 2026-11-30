-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.straight_crossed_rule
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:45:08.664932+00:00
-- url     : https://prove2.me/submissions/b84789bb-4377-46b2-a68e-c19452326077
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b6.hex_4f.Thm_RamanujanLiftTower136_Tower_computing_generators
import Theorems.hex_dd.hex_89.Thm_RamanujanLiftTower136_Tower_mean_zero_spectral_bound

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma F_inv_nat (k : ℕ) (hk : k ≠ 0) : ((k : F))⁻¹ = ⟨1/k, 0⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp; field_simp

lemma omega_eq : omega = ⟨1/2, 1/2⟩ := by
  unfold omega r; rw [div_eq_mul_inv]
  have := F_inv_nat 2 (by norm_num); push_cast at this; rw [this]
  ext <;> simp

lemma fc_eq (m : Fin 8 → ℤ) : fromCoordinates m =
   ⟨⟨m 0 + m 1/2 + 5*m 4/4 + 11*m 5/4 - 17*m 7/4, m 1/2 + m 4/4 + 3*m 5/4 - m 6/2 - m 7/4⟩,
    ⟨5*m 2/2 + 11*m 3/2 + m 6/2 + m 7/4, m 2/2 + 3*m 3/2 + m 7/4⟩,
    ⟨5*m 4/4 + 11*m 5/4 + 17*m 7/12, m 4/4 + 3*m 5/4 + m 6/6 + m 7/12⟩,
    ⟨m 6/6 + m 7/12, m 7/12⟩⟩ := by
  have h6 : (1/6 : F) = ⟨1/6, 0⟩ := by
    have := F_inv_nat 6 (by norm_num); push_cast at this; rw [one_div, this]
  have h2 : (1/2 : F) = ⟨1/2, 0⟩ := by
    have := F_inv_nat 2 (by norm_num); push_cast at this; rw [one_div, this]
  simp only [fromCoordinates, Fin.sum_univ_eight, integerBasis, eta, omega_eq, qu, qv, h6, h2,
    scalar, r, qi, qj, qk]
  ext <;> simp <;> ring


end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical Polynomial

lemma selectedRoot_spec {P : ℤ_[2] → Prop} (h : ∃ x, P x) : P (selectedRoot P) := by
  unfold selectedRoot; rw [dif_pos h]; exact h.choose_spec

lemma norm_odd_Zp (k : ℤ) (hk : ¬ (2:ℤ) ∣ k) : ‖(k : ℤ_[2])‖ = 1 := by
  apply le_antisymm (PadicInt.norm_le_one _)
  apply not_lt.1; rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast hk

lemma norm_two_Zp : ‖(2 : ℤ_[2])‖ = 1/2 := by
  have := PadicInt.norm_p (p := 2); push_cast at this; rw [this]; norm_num

lemma mem_span_two_of_norm {z : ℤ_[2]} (h : ‖z‖ < 1) : z ∈ Ideal.span {(2 : ℤ_[2])} := by
  rw [Ideal.mem_span_singleton]; have := (PadicInt.norm_lt_one_iff_dvd z).1 h; exact_mod_cast this

lemma alpha_spec : alpha^2 + 3*alpha - 2 = 0 ∧ alpha ∈ Ideal.span {(2 : ℤ_[2])} := by
  unfold alpha
  apply selectedRoot_spec (P := fun x => x^2 + 3*x - 2 = 0 ∧ x ∈ Ideal.span {(2 : ℤ_[2])})
  have h3 : ‖(3 : ℤ_[2])‖ = 1 := by exact_mod_cast norm_odd_Zp 3 (by decide)
  have hn : ‖(X^2 + C 3 * X - C 2 : ℤ_[2][X]).aeval (0:ℤ_[2])‖ <
      ‖(Polynomial.derivative (X^2 + C 3 * X - C 2 : ℤ_[2][X])).aeval (0:ℤ_[2])‖ ^ 2 := by
    simp [h3, norm_two_Zp]; norm_num
  obtain ⟨z, hz, hz2, -⟩ := hensels_lemma hn
  refine ⟨z, ?_, ?_⟩
  · simpa using hz
  · apply mem_span_two_of_norm; simpa [h3] using hz2

lemma zeta_spec : zeta^2 + zeta + 2 = 0 ∧ zeta ∈ Ideal.span {(2 : ℤ_[2])} := by
  unfold zeta
  apply selectedRoot_spec (P := fun x => x^2 + x + 2 = 0 ∧ x ∈ Ideal.span {(2 : ℤ_[2])})
  have hn : ‖(X^2 + X + C 2 : ℤ_[2][X]).aeval (0:ℤ_[2])‖ <
      ‖(Polynomial.derivative (X^2 + X + C 2 : ℤ_[2][X])).aeval (0:ℤ_[2])‖ ^ 2 := by
    simp [norm_two_Zp]; norm_num
  obtain ⟨z, hz, hz2, -⟩ := hensels_lemma hn
  refine ⟨z, ?_, ?_⟩
  · simpa using hz
  · apply mem_span_two_of_norm; simpa using hz2

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical

/-- Matrices with integral entries, even upper-right entry and unit determinant. -/
def GoodMat (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (A B C E : ℤ_[2]) : Prop :=
  g 0 0 = A ∧ g 0 1 = 2*B ∧ g 1 0 = C ∧ g 1 1 = E ∧ IsUnit (A*E - 2*B*C)

lemma two_nonunit : ¬ IsUnit (2 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  have := PadicInt.norm_p (p := 2); push_cast at this; rw [this]; norm_num

lemma isUnit_of_sub_two_mul {x y : ℤ_[2]} (h : IsUnit (x - 2*y)) : IsUnit x := by
  by_contra hx
  have h1 : x ∈ IsLocalRing.maximalIdeal ℤ_[2] := hx
  have h2 : 2*y ∈ IsLocalRing.maximalIdeal ℤ_[2] :=
    Ideal.mul_mem_right _ _ (show (2:ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] from two_nonunit)
  exact (IsLocalRing.maximalIdeal ℤ_[2]).ne_top_iff_one.1 (Ideal.IsMaximal.ne_top inferInstance)
    (by have := Ideal.sub_mem _ h1 h2; exact (IsLocalRing.mem_maximalIdeal _).1 this h |>.elim)

lemma GoodMat.unitE {g A B C E} (h : GoodMat g A B C E) : IsUnit E := by
  have := isUnit_of_sub_two_mul (y := B*C) (by rw [← mul_assoc]; exact h.2.2.2.2)
  exact isUnit_of_mul_isUnit_right this

lemma GoodMat.unitA {g A B C E} (h : GoodMat g A B C E) : IsUnit A := by
  have := isUnit_of_sub_two_mul (y := B*C) (by rw [← mul_assoc]; exact h.2.2.2.2)
  exact isUnit_of_mul_isUnit_left this

lemma den_unit {C E : ℤ_[2]} (hE : IsUnit E) (t : ℤ_[2]) : IsUnit (2*C*t + E) := by
  have : IsUnit (2*C*t + E - 2*(C*t)) := by ring_nf; exact hE
  apply isUnit_of_sub_two_mul this

lemma coe_two_Zp : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
  have := PadicInt.coe_natCast (p := 2) 2; exact_mod_cast this

lemma toPadicInt_of_norm (y : ℚ_[2]) (h : ‖y‖ ≤ 1) : ((toPadicInt y : ℤ_[2]) : ℚ_[2]) = y := by
  unfold toPadicInt; erw [dif_pos h]

lemma toPadicInt_coe (x : ℤ_[2]) : toPadicInt (x : ℚ_[2]) = x :=
  PadicInt.ext (toPadicInt_of_norm _ x.2)

/-- The fractional-linear value in `ℤ_[2]`. -/
lemma phi_spec {g A B C E} (h : GoodMat g A B C E) (t : ℤ_[2]) :
    phi g t * (2*C*t + E) = A*t + B := by
  obtain ⟨u, hu⟩ := den_unit h.unitE (C := C) t
  have key : ((g 0 0 * (t : ℚ_[2]) + g 0 1 / 2) / (2*g 1 0*(t : ℚ_[2]) + g 1 1)) =
      (((A*t + B) * (u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) := by
    rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1]
    have hu' : ((2*C*t+E : ℤ_[2]) : ℚ_[2]) = ((u : ℤ_[2]) : ℚ_[2]) := by rw [hu]
    have hne : ((u : ℤ_[2]) : ℚ_[2]) ≠ 0 := by
      intro h0; exact u.ne_zero (PadicInt.ext h0)
    have hinv : (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = ((u : ℤ_[2]) : ℚ_[2])⁻¹ := by
      have h1 : ((u : ℤ_[2]) : ℚ_[2]) * (((u⁻¹ : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = 1 := by
        rw [← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one]
      exact eq_inv_of_mul_eq_one_right h1
    push_cast [coe_two_Zp] at hu' ⊢
    rw [hinv, ← hu']
    field_simp
  unfold phi; rw [key, toPadicInt_coe, ← hu, mul_assoc, Units.inv_mul, mul_one]

lemma phi_sub {g A B C E} (h : GoodMat g A B C E) (t u : ℤ_[2]) :
    (phi g t - phi g u) * ((2*C*t + E) * (2*C*u + E)) = (A*E - 2*B*C) * (t - u) := by
  have h1 := phi_spec h t; have h2 := phi_spec h u
  linear_combination (2*C*u+E) * h1 - (2*C*t+E) * h2

lemma valuation_unit {u : ℤ_[2]} (hu : IsUnit u) : u.valuation = 0 := by
  obtain ⟨v, rfl⟩ := hu
  have h := PadicInt.valuation_mul (x := (v : ℤ_[2])) (y := ((v⁻¹ : ℤ_[2]ˣ) : ℤ_[2]))
    v.ne_zero (v⁻¹).ne_zero
  rw [Units.mul_inv, PadicInt.valuation_one] at h; omega

lemma phi_isometry {g A B C E} (h : GoodMat g A B C E) (t u : ℤ_[2]) (htu : t ≠ u) :
    phi g t ≠ phi g u ∧ (phi g t - phi g u).valuation = (t - u).valuation := by
  have hs := phi_sub h t u
  have hd : IsUnit ((2*C*t + E) * (2*C*u + E)) := (den_unit h.unitE t).mul (den_unit h.unitE u)
  have hdet := h.2.2.2.2
  have htu' : t - u ≠ 0 := sub_ne_zero.2 htu
  have hne : phi g t - phi g u ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hs
    exact (mul_ne_zero hdet.ne_zero htu') hs.symm
  refine ⟨sub_ne_zero.1 hne, ?_⟩
  have := congrArg PadicInt.valuation hs
  rw [PadicInt.valuation_mul hne hd.ne_zero, PadicInt.valuation_mul hdet.ne_zero htu',
    valuation_unit hd, valuation_unit hdet] at this
  omega

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical

lemma exists_half_alpha : ∃ a : ℤ_[2], alpha = 2*a := by
  have := alpha_spec.2; rw [Ideal.mem_span_singleton] at this; exact this
lemma exists_half_zeta : ∃ c : ℤ_[2], zeta = 2*c := by
  have := zeta_spec.2; rw [Ideal.mem_span_singleton] at this; exact this
noncomputable def aH : ℤ_[2] := exists_half_alpha.choose
noncomputable def cH : ℤ_[2] := exists_half_zeta.choose
lemma alpha_eq : alpha = 2*aH := exists_half_alpha.choose_spec
lemma zeta_eq : zeta = 2*cH := exists_half_zeta.choose_spec
lemma three_unit : IsUnit (3 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]; exact_mod_cast norm_odd_Zp 3 (by decide)
noncomputable def u3 : ℤ_[2] := ((three_unit.unit⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
lemma u3_mul : 3 * u3 = 1 := by
  unfold u3; have := three_unit.unit.mul_inv; simpa using this
@[simp] lemma coe_ofNat_Zp (n : ℕ) [n.AtLeastTwo] :
    ((ofNat(n) : ℤ_[2]) : ℚ_[2]) = ofNat(n) := by
  rw [← Nat.cast_ofNat (R := ℤ_[2]), PadicInt.coe_natCast, Nat.cast_ofNat]
lemma coe_u3 : ((u3 : ℤ_[2]) : ℚ_[2]) = 1/3 := by
  have h := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) u3_mul
  simp at h
  rw [eq_div_iff (by norm_num)]; linear_combination h

lemma coe_alpha : ((alpha : ℤ_[2]) : ℚ_[2]) = 2 * (aH : ℚ_[2]) := by
  rw [alpha_eq]; push_cast [coe_two_Zp]; ring
lemma coe_zeta : ((zeta : ℤ_[2]) : ℚ_[2]) = 2 * (cH : ℚ_[2]) := by
  rw [zeta_eq]; push_cast [coe_two_Zp]; ring

section
variable (m : Fin 8 → ℤ)
noncomputable def G00 : ℤ_[2] := -(4*aH*cH*m 7 - 6*aH*m 1 + 6*aH*m 2 + 18*aH*m 3 - 6*aH*m 4 - 18*aH*m 5 + 4*aH*m 6 + 6*aH*m 7 + 2*cH*m 6 + 4*cH*m 7 - 3*m 0 - 6*m 1 + 12*m 2 + 30*m 3 - 12*m 4 - 30*m 5 + 5*m 6 + 14*m 7)*u3
noncomputable def G01h : ℤ_[2] := -(6*aH*cH*m 2 + 18*aH*cH*m 3 + 4*aH*cH*m 7 + 3*aH*m 2 + 9*aH*m 3 - 3*aH*m 4 - 9*aH*m 5 - 2*aH*m 6 + 12*cH*m 2 + 30*cH*m 3 + 2*cH*m 6 + 4*cH*m 7 + 6*m 2 + 15*m 3 - 6*m 4 - 15*m 5 - m 6 - 4*m 7)*u3
noncomputable def G10 : ℤ_[2] := -2*(6*aH*cH*m 2 + 18*aH*cH*m 3 + 2*aH*cH*m 7 + 3*aH*m 4 + 9*aH*m 5 + 2*aH*m 6 + 12*cH*m 2 + 30*cH*m 3 + cH*m 6 + 2*cH*m 7 + 6*m 4 + 15*m 5 + m 6 + 4*m 7)*u3
noncomputable def G11 : ℤ_[2] := (4*aH*cH*m 7 + 6*aH*m 1 + 6*aH*m 2 + 18*aH*m 3 - 8*aH*m 6 + 2*cH*m 6 + 4*cH*m 7 + 3*m 0 + 6*m 1 + 12*m 2 + 30*m 3 - 4*m 6 - 16*m 7)*u3
end

lemma psi_conj_fc (m : Fin 8 → ℤ) :
    psi (conjugate (fromCoordinates m)) 0 0 = G00 m ∧
    psi (conjugate (fromCoordinates m)) 0 1 = 2 * G01h m ∧
    psi (conjugate (fromCoordinates m)) 1 0 = G10 m ∧
    psi (conjugate (fromCoordinates m)) 1 1 = G11 m := by
  rw [fc_eq]
  simp only [psi, conjugate, embedDyadic, matI, matJ, G00, G01h, G10, G11]
  simp [Matrix.mul_apply, Fin.sum_univ_two, coe_alpha, coe_zeta, coe_u3, coe_two_Zp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma r_dyadic_sq : (2*(alpha : ℚ_[2]) + 3)^2 = 17 := by
  have h := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) alpha_spec.1
  simp at h; linear_combination 4*h

lemma embed_add (x y : F) : embedDyadic (x + y) = embedDyadic x + embedDyadic y := by
  simp [embedDyadic]; ring
lemma embed_neg (x : F) : embedDyadic (-x) = -embedDyadic x := by
  simp [embedDyadic]; ring
lemma embed_mul (x y : F) : embedDyadic (x * y) = embedDyadic x * embedDyadic y := by
  simp [embedDyadic]; linear_combination (-(x.im : ℚ_[2])*(y.im : ℚ_[2])) * r_dyadic_sq
lemma embed_ofNat (n : ℕ) [n.AtLeastTwo] : embedDyadic (ofNat(n) : F) = ofNat(n) := by
  simp [embedDyadic, re_ofNat, im_ofNat]

lemma zeta_rel : (zeta : ℚ_[2])^2 + zeta + 2 = 0 := by
  have h := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) zeta_spec.1
  simpa using h

lemma det_psi (y : D) : Matrix.det (psi y) = embedDyadic (nrd y) := by
  have hn : embedDyadic (nrd y) = embedDyadic y.re ^ 2 + embedDyadic y.imI ^ 2 +
      3 * embedDyadic y.imJ ^ 2 + 3 * embedDyadic y.imK ^ 2 := by
    simp only [nrd, embed_add, embed_mul, pow_two, embed_ofNat]
  rw [hn, Matrix.det_fin_two]
  simp [psi, matI, matJ, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (-(embedDyadic y.imI)^2 - 3*(embedDyadic y.imK)^2) * zeta_rel

lemma psi_mul_conj (y : D) : psi y * psi (conjugate y) = embedDyadic (nrd y) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) := by
  have hn : embedDyadic (nrd y) = embedDyadic y.re ^ 2 + embedDyadic y.imI ^ 2 +
      3 * embedDyadic y.imJ ^ 2 + 3 * embedDyadic y.imK ^ 2 := by
    simp only [nrd, embed_add, embed_mul, pow_two, embed_ofNat]
  rw [hn]
  ext i j; fin_cases i <;> fin_cases j <;>
  · simp [psi, conjugate, embed_neg, matI, matJ, Matrix.mul_apply, Fin.sum_univ_two]
    first | ring1 | linear_combination (-(embedDyadic y.imI)^2 - 3*(embedDyadic y.imK)^2) * zeta_rel

lemma psi_neg (y : D) : psi (-y) = - psi y := by
  ext i j; simp [psi, embed_neg]; ring

lemma conj_conj (y : D) : conjugate (conjugate y) = y := by
  simp [conjugate]
lemma nrd_conj (y : D) : nrd (conjugate y) = nrd y := by
  simp [nrd, conjugate]

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

lemma mem_labels {p : ℕ} {m : Fin 8 → ℤ} (h : m ∈ labels p) :
    (nrd (fromCoordinates m) = primeGenerator p ∧ positiveSign m) ∧ m ∈ coordinateBox p := by
  unfold labels at h
  rw [List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter] at h
  exact ⟨h.2, h.1⟩

lemma balanced_cases (p s : ℕ) :
    generatorTest p s (balancedCoordinates p s) ∨ balancedCoordinates p s = (0,0) := by
  unfold balancedCoordinates
  simp only
  generalize hL : (List.mergeSort _ pairLex) = L
  cases L with
  | nil => right; rfl
  | cons x xs =>
    left
    have hx : x ∈ (List.mergeSort (((Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉)).product
        (Finset.Icc (-(20 * ⌈Real.sqrt p⌉)) (20 * ⌈Real.sqrt p⌉))).filter (generatorTest p s)).toList
        pairLex) := by rw [hL]; exact List.mem_cons_self
    rw [List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter] at hx
    simpa using hx.2

lemma nrd_eq_zero {y : D} (h : nrd y = 0) : y = 0 := by
  have h1 := congrArg QuadraticAlgebra.re h
  simp [nrd, pow_two] at h1
  have s1 := mul_self_nonneg y.re.re
  have s2 := mul_self_nonneg y.re.im
  have s3 := mul_self_nonneg y.imI.re
  have s4 := mul_self_nonneg y.imI.im
  have s5 := mul_self_nonneg y.imJ.re
  have s6 := mul_self_nonneg y.imJ.im
  have s7 := mul_self_nonneg y.imK.re
  have s8 := mul_self_nonneg y.imK.im
  have a1 : y.re.re = 0 := by nlinarith
  have a2 : y.re.im = 0 := by nlinarith
  have a3 : y.imI.re = 0 := by nlinarith
  have a4 : y.imI.im = 0 := by nlinarith
  have a5 : y.imJ.re = 0 := by nlinarith
  have a6 : y.imJ.im = 0 := by nlinarith
  have a7 : y.imK.re = 0 := by nlinarith
  have a8 : y.imK.im = 0 := by nlinarith
  ext <;> simp [a1, a2, a3, a4, a5, a6, a7, a8]

lemma fc_eq_zero {m : Fin 8 → ℤ} (h : fromCoordinates m = 0) : m = 0 := by
  rw [fc_eq] at h
  have e1 := congrArg (fun y : D => y.re.re) h
  have e2 := congrArg (fun y : D => y.re.im) h
  have e3 := congrArg (fun y : D => y.imI.re) h
  have e4 := congrArg (fun y : D => y.imI.im) h
  have e5 := congrArg (fun y : D => y.imJ.re) h
  have e6 := congrArg (fun y : D => y.imJ.im) h
  have e7 := congrArg (fun y : D => y.imK.re) h
  have e8 := congrArg (fun y : D => y.imK.im) h
  simp at e1 e2 e3 e4 e5 e6 e7 e8
  have q7 : (m 7 : ℚ) = 0 := by exact_mod_cast e8
  have q6 : (m 6 : ℚ) = 0 := by linarith
  have q5 : (m 5 : ℚ) = 0 := by linarith
  have q4 : (m 4 : ℚ) = 0 := by linarith
  have q3 : (m 3 : ℚ) = 0 := by linarith
  have q2 : (m 2 : ℚ) = 0 := by linarith
  have q1 : (m 1 : ℚ) = 0 := by linarith
  have q0 : (m 0 : ℚ) = 0 := by linarith
  funext s; fin_cases s <;> simp <;> assumption_mod_cast

lemma admissible_odd {p : ℕ} (hp : admissible p) : p % 2 = 1 := by
  rcases hp.1.eq_two_or_odd with h | h
  · have := hp.2; rw [h] at this; norm_num at this
  · exact h

lemma embed_omega : embedDyadic omega = 2*(aH : ℚ_[2]) + 2 := by
  rw [omega_eq]; simp [embedDyadic, coe_alpha]; ring

/-- The dyadic image of the selected generator is a 2-adic unit whenever a label exists. -/
lemma embed_pg_unit (p : ℕ) (hp : admissible p) (j : Label p) :
    ∃ u : ℤ_[2], IsUnit u ∧ embedDyadic (primeGenerator p) = u := by
  have hm := mem_labels (List.get_mem (labels p) j)
  rcases balanced_cases p (smallerRoot p) with hg | h0
  · obtain ⟨h1, -, -, -⟩ := hg
    set A := (balancedCoordinates p (smallerRoot p)).1
    set B := (balancedCoordinates p (smallerRoot p)).2
    have hA : ¬ (2:ℤ) ∣ A := by
      intro ⟨k, hk⟩
      have := admissible_odd hp
      have h2 : ((p:ℤ)) % 2 = 1 := by omega
      rw [← h1, hk] at h2
      have : (2 * k) ^ 2 + 2 * k * B - 4 * B ^ 2 = 2 * (2*k^2 + k*B - 2*B^2) := by ring
      omega
    refine ⟨(A : ℤ_[2]) + 2*B*(aH + 1), ?_, ?_⟩
    · apply isUnit_of_sub_two_mul (y := B*(aH+1))
      have : (A : ℤ_[2]) + 2*B*(aH + 1) - 2 * (B*(aH+1)) = A := by ring
      rw [this, PadicInt.isUnit_iff]; exact norm_odd_Zp A hA
    · unfold primeGenerator; simp only
      rw [embed_add, embed_mul, embed_omega]
      simp [embedDyadic]; ring
  · exfalso
    have hz : primeGenerator p = 0 := by
      unfold primeGenerator; simp only; rw [h0]; simp
    have := nrd_eq_zero (hm.1.1.trans hz)
    have hm0 := fc_eq_zero this
    obtain ⟨s, hs, -⟩ := hm.1.2
    rw [hm0] at hs; simp at hs

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical

lemma good_of_label (p : ℕ) (hp : admissible p) (m : Fin 8 → ℤ) (hm : m ∈ labels p) :
    GoodMat (psi (conjugate (fromCoordinates m))) (G00 m) (G01h m) (G10 m) (G11 m) := by
  obtain ⟨h00, h01, h10, h11⟩ := psi_conj_fc m
  refine ⟨h00, h01, h10, h11, ?_⟩
  obtain ⟨⟨hn, -⟩, -⟩ := mem_labels hm
  obtain ⟨j, hj⟩ := List.get_of_mem hm
  obtain ⟨u, hu, he⟩ := embed_pg_unit p hp j
  have hdet : ((G00 m * G11 m - 2 * G01h m * G10 m : ℤ_[2]) : ℚ_[2]) =
      Matrix.det (psi (conjugate (fromCoordinates m))) := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11]; push_cast [coe_two_Zp]; ring
  rw [det_psi, nrd_conj, hn, he] at hdet
  rw [PadicInt.ext hdet]; exact hu

lemma good_neighbor (p : ℕ) (hp : admissible p) (j : Label p) :
    GoodMat (neighborMatrix p j) (G00 ((labels p).get j)) (G01h ((labels p).get j))
      (G10 ((labels p).get j)) (G11 ((labels p).get j)) :=
  good_of_label p hp _ (List.get_mem _ _)

theorem dyadic_isometry' (p : ℕ) (hp : admissible p) (j : Label p)
    (t u : ℤ_[2]) (htu : t ≠ u) :
  phi (neighborMatrix p j) t ≠ phi (neighborMatrix p j) u ∧
  (phi (neighborMatrix p j) t - phi (neighborMatrix p j) u).valuation = (t-u).valuation :=
  phi_isometry (good_neighbor p hp j) t u htu

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical

lemma toZModPow_eq_iff' (n : ℕ) (x y : ℤ_[2]) :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ (2:ℤ_[2])^n ∣ x - y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  norm_num

lemma unit_odd {v : ℤ_[2]} (hv : IsUnit v) : ∃ k, v = 1 + 2*k := by
  have h1 : IsUnit (PadicInt.toZMod v) := hv.map _
  have h2 : PadicInt.toZMod v = 1 := by
    generalize PadicInt.toZMod v = w at h1
    revert w; decide
  have h3 : v - 1 ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, h2, map_one, sub_self]
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h3
  obtain ⟨k, hk⟩ := h3
  exact ⟨k, by push_cast at hk; linear_combination hk⟩

lemma phi_congr {g A B C E} (h : GoodMat g A B C E) (n : ℕ) {s s' : ℤ_[2]}
    (hs : PadicInt.toZModPow n s = PadicInt.toZModPow n s') :
    PadicInt.toZModPow n (phi g s) = PadicInt.toZModPow n (phi g s') := by
  rw [toZModPow_eq_iff'] at hs ⊢
  have hsub := phi_sub h s s'
  have hd : IsUnit ((2*C*s + E) * (2*C*s' + E)) := (den_unit h.unitE s).mul (den_unit h.unitE s')
  have : (2:ℤ_[2])^n ∣ (phi g s - phi g s') * ((2*C*s + E) * (2*C*s' + E)) := by
    rw [hsub]; exact Dvd.dvd.mul_left hs _
  exact (IsUnit.dvd_mul_right hd).1 this

lemma phi_shift {g A B C E} (h : GoodMat g A B C E) (n : ℕ) (s : ℤ_[2]) :
    PadicInt.toZModPow (n+1) (phi g (s + 2^n)) = PadicInt.toZModPow (n+1) (phi g s) + 2^n := by
  have hsub := phi_sub h (s + 2^n) s
  have hd : IsUnit ((2*C*(s + 2^n) + E) * (2*C*s + E)) :=
    (den_unit h.unitE _).mul (den_unit h.unitE s)
  obtain ⟨D, hD⟩ := hd
  have hv : IsUnit ((A*E - 2*B*C) * ((D⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) := h.2.2.2.2.mul (Units.isUnit _)
  obtain ⟨k, hk⟩ := unit_odd hv
  have key : phi g (s + 2^n) = phi g s + 2^n + 2^(n+1) * k := by
    have e1 : phi g (s + 2^n) - phi g s = 2^n * ((A*E - 2*B*C) * ((D⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) := by
      have := congrArg (· * ((D⁻¹ : ℤ_[2]ˣ) : ℤ_[2])) hsub
      rw [← hD, mul_assoc, Units.mul_inv, mul_one] at this
      rw [this]; ring
    rw [hk] at e1; linear_combination e1
  rw [key, map_add, map_add, map_mul, map_pow, map_pow]
  have : (PadicInt.toZModPow (n+1) (2 : ℤ_[2]))^(n+1) = 0 := by
    rw [← map_pow]
    have h2 : ((2:ℤ_[2])^(n+1)) = ((2^(n+1) : ℕ) : ℤ_[2]) := by push_cast; ring
    rw [h2, map_natCast, ZMod.natCast_self]
  rw [this, zero_mul, add_zero, map_ofNat]

lemma phi_comp {g h : Matrix (Fin 2) (Fin 2) ℚ_[2]} {A B C E A' B' C' E' : ℤ_[2]}
    (hg : GoodMat g A B C E) (hh : GoodMat h A' B' C' E') (c : ℤ_[2])
    (hhg : h * g = (c : ℚ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2])) (t : ℤ_[2]) :
    phi h (phi g t) = t := by
  have hw := phi_spec hg t
  have hden := den_unit hg.unitE (C := C) t
  have hden' := den_unit hh.unitE (C := C') (phi g t)
  have hw' := phi_spec hh (phi g t)
  obtain ⟨g00, g01, g10, g11, -⟩ := hg
  obtain ⟨h00, h01, h10, h11, -⟩ := hh
  have e00 := congrFun (congrFun hhg 0) 0
  have e01 := congrFun (congrFun hhg 0) 1
  have e10 := congrFun (congrFun hhg 1) 0
  have e11 := congrFun (congrFun hhg 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, g00, g01, g10, g11, h00, h01, h10, h11] at e00 e01 e10 e11
  have f00 : A'*A + 2*B'*C = c := PadicInt.ext (by push_cast [coe_two_Zp]; linear_combination e00)
  have f01 : A'*B + B'*E = 0 := by
    have : 2*(A'*B + B'*E) = 0 := PadicInt.ext (by push_cast [coe_two_Zp]; linear_combination e01)
    simpa using this
  have f10 : C'*A + E'*C = 0 := PadicInt.ext (by push_cast [coe_two_Zp]; linear_combination e10)
  have f11 : 2*C'*B + E'*E = c := PadicInt.ext (by push_cast [coe_two_Zp]; linear_combination e11)
  have hX : (A' * phi g t + B' - t*(2*C'*phi g t + E')) * (2*C*t + E) = 0 := by
    linear_combination (A' - 2*t*C')*hw + t*f00 + f01 - 2*t^2*f10 - t*f11
  have hX' := (hden.mul_left_eq_zero).1 hX
  apply hden'.mul_right_cancel
  rw [hw']; linear_combination hX'

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical

lemma toZModPow_val (n : ℕ) (x : ZMod (2^n)) :
    PadicInt.toZModPow n (((x.val : ℕ)) : ℤ_[2]) = x := by
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma cast_toZModPow_succ (n : ℕ) (Y : ℤ_[2]) :
    (((PadicInt.toZModPow (n+1) Y).val : ℕ) : ZMod (2^n)) = PadicInt.toZModPow n Y := by
  rw [← ZMod.cast_eq_val]; exact PadicInt.cast_toZModPow n (n+1) (by omega) Y

lemma conj_neg (y : D) : conjugate (-y) = -conjugate y := by
  ext <;> simp [conjugate]

/-- The reverse label inverts the fractional-linear map. -/
lemma rev_mul (p : ℕ) (hp : admissible p) (j : Label p)
    (hrev : conjugate (generator p j) = generator p (reverse p j) ∨
      conjugate (generator p j) = -generator p (reverse p j)) :
    ∃ c : ℤ_[2], neighborMatrix p (reverse p j) * neighborMatrix p j =
      (c : ℚ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2]) := by
  obtain ⟨u, -, hu⟩ := embed_pg_unit p hp j
  have hn : nrd (generator p j) = primeGenerator p :=
    (mem_labels (List.get_mem (labels p) j)).1.1
  have hpm := psi_mul_conj (generator p j)
  rw [hn, hu] at hpm
  unfold neighborMatrix
  rcases hrev with h | h
  · rw [← h, conj_conj]; exact ⟨u, hpm⟩
  · have : generator p (reverse p j) = -conjugate (generator p j) := by rw [h]; simp
    rw [this, conj_neg, conj_conj, psi_neg, neg_mul, hpm]
    exact ⟨-u, by push_cast; rw [neg_smul]⟩

section Tower
variable (p : ℕ) (hp : admissible p)
  (hrev : ∀ j : Label p, conjugate (generator p j) = generator p (reverse p j) ∨
      conjugate (generator p j) = -generator p (reverse p j))
  (hinv : Function.Involutive (reverse p))
include hp

lemma neighbor_eq (n : ℕ) (t : Vertex n) (j : Label p) :
    neighbor p n t j = PadicInt.toZModPow n (phi (neighborMatrix p j) (t.val : ℤ_[2])) := rfl

include hrev in
lemma phi_rev (j : Label p) (Y : ℤ_[2]) :
    phi (neighborMatrix p (reverse p j)) (phi (neighborMatrix p j) Y) = Y := by
  obtain ⟨c, hc⟩ := rev_mul p hp j (hrev j)
  exact phi_comp (good_neighbor p hp j) (good_neighbor p hp (reverse p j)) c hc Y

include hrev in
lemma step_step (n : ℕ) (t : Vertex n) (j : Label p) :
    neighbor p n (neighbor p n t j) (reverse p j) = t := by
  rw [neighbor_eq p hp n (neighbor p n t j)]
  have h1 : PadicInt.toZModPow n (((neighbor p n t j).val : ℕ) : ℤ_[2]) =
      PadicInt.toZModPow n (phi (neighborMatrix p j) (t.val : ℤ_[2])) := by
    rw [toZModPow_val]; rfl
  rw [phi_congr (good_neighbor p hp (reverse p j)) n h1, phi_rev p hp hrev, toZModPow_val]

include hrev hinv in
lemma graph_valid (n : ℕ) : (graph p n).Valid := by
  refine ⟨hinv, fun j => ?_, fun t j => step_step p hp hrev n t j⟩
  constructor
  · intro a b hab
    have := congrArg (fun x => neighbor p n x (reverse p j)) hab
    simpa [graph, step_step p hp hrev] using this
  · intro s
    refine ⟨neighbor p n s (reverse p j), ?_⟩
    have := step_step p hp hrev n s (reverse p j)
    rw [hinv j] at this; exact this

lemma reduction_neighbor (n : ℕ) (w : Vertex (n+1)) (j : Label p) :
    reduction n (neighbor p (n+1) w j) = neighbor p n (reduction n w) j := by
  unfold reduction
  rw [neighbor_eq p hp (n+1), cast_toZModPow_succ, neighbor_eq p hp n]
  apply phi_congr (good_neighbor p hp j) n
  rw [toZModPow_val, map_natCast]

end Tower

lemma sheet_val (n : ℕ) (t : Vertex n) (b : Bool) :
    (sheet n t b).val = t.val + (if b then 1 else 0)*2^n := by
  unfold sheet
  rw [ZMod.val_natCast_of_lt]
  have := ZMod.val_lt t
  cases b <;> simp [pow_succ] <;> omega

lemma reduction_sheet (n : ℕ) (t : Vertex n) (b : Bool) : reduction n (sheet n t b) = t := by
  unfold reduction; rw [sheet_val]
  cases b <;> simp

lemma eq_sheet (n : ℕ) (w : Vertex (n+1)) :
    w = sheet n (reduction n w) (decide (2^n ≤ w.val)) := by
  apply ZMod.val_injective
  rw [sheet_val]
  unfold reduction
  rw [ZMod.val_natCast]
  have h2 : w.val < 2*2^n := calc w.val < 2^(n+1) := ZMod.val_lt w
    _ = 2*2^n := by ring
  by_cases h : 2^n ≤ w.val
  · simp only [h, decide_true, if_true, one_mul]
    rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [h, decide_false]
    rw [Nat.mod_eq_of_lt (by omega)]; simp

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical

lemma two_pow_succ_zero (n : ℕ) : (2^n : ZMod (2^(n+1))) + 2^n = 0 := by
  have : ((2^(n+1) : ℕ) : ZMod (2^(n+1))) = 0 := ZMod.natCast_self _
  push_cast at this; rw [← this]; ring

lemma decomp (n : ℕ) (Y : ℤ_[2]) :
    (PadicInt.toZModPow (n+1) Y).val =
      (PadicInt.toZModPow n Y).val + 2^n * ((PadicInt.toZModPow (n+1) Y).val / 2^n) ∧
    (PadicInt.toZModPow (n+1) Y).val / 2^n < 2 := by
  have h1 := cast_toZModPow_succ n Y
  have h2 : (PadicInt.toZModPow n Y).val = (PadicInt.toZModPow (n+1) Y).val % 2^n := by
    rw [← h1, ZMod.val_natCast]
  have h3 : (PadicInt.toZModPow (n+1) Y).val < 2*2^n :=
    calc _ < 2^(n+1) := ZMod.val_lt _
      _ = 2*2^n := by ring
  refine ⟨by rw [h2]; exact (Nat.mod_add_div _ _).symm, ?_⟩
  exact Nat.div_lt_of_lt_mul (by linarith)

lemma liftBit_eq (p n : ℕ) (t : Vertex n) (j : Label p) :
    liftBit p n t j = decide
      ((PadicInt.toZModPow (n+1) (phi (neighborMatrix p j) (t.val : ℤ_[2]))).val / 2^n = 1) := by
  unfold liftBit
  simp only
  obtain ⟨h1, -⟩ := decomp n (phi (neighborMatrix p j) (t.val : ℤ_[2]))
  rw [neighbor]
  generalize (PadicInt.toZModPow (n+1) (phi (neighborMatrix p j) (t.val : ℤ_[2]))).val = a at h1 ⊢
  generalize (PadicInt.toZModPow n (phi (neighborMatrix p j) (t.val : ℤ_[2]))).val = b at h1 ⊢
  generalize a / 2^n = q at h1 ⊢
  have hpos : (0:ℤ) < 2^n := by positivity
  have e : ((a:ℤ) - (b:ℤ)) = 2^n * (q : ℤ) := by
    have := congrArg (Nat.cast : ℕ → ℤ) h1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at this
    linarith
  rw [e, Int.mul_ediv_cancel_left _ (ne_of_gt hpos)]
  simp only [decide_eq_decide]; constructor <;> intro h <;> omega

/-- In `ZMod (2^(n+1))`, write a residue from its low part and top bit. -/
lemma zmod_of_decomp (n : ℕ) (w : ZMod (2^(n+1))) (y0 q : ℕ) (h : w.val = y0 + 2^n * q) :
    w = ((y0 + 2^n * q : ℕ) : ZMod (2^(n+1))) := by
  rw [← h, ZMod.natCast_zmod_val]

lemma sheet_eq (n : ℕ) (t : Vertex n) (b : Bool) :
    sheet n t b = ((t.val + (if b then 1 else 0) * 2^n : ℕ) : ZMod (2^(n+1))) := rfl

section
variable (p : ℕ) (hp : admissible p)
  (hrev : ∀ j : Label p, conjugate (generator p j) = generator p (reverse p j) ∨
      conjugate (generator p j) = -generator p (reverse p j))
include hp

theorem lift_rule (n : ℕ) : liftRule p n := by
  intro t j b
  set Y := phi (neighborMatrix p j) (t.val : ℤ_[2]) with hY
  obtain ⟨hd, hq⟩ := decomp n Y
  have hw := zmod_of_decomp n _ _ _ hd
  rw [liftBit_eq, ← hY]
  have hs : (((sheet n t b).val : ℕ) : ℤ_[2]) = (t.val : ℤ_[2]) + (if b then 1 else 0) * 2^n := by
    rw [sheet_val]; push_cast; ring
  rw [neighbor_eq p hp (n+1), hs]
  have hy : neighbor p n t j = PadicInt.toZModPow n Y := rfl
  rw [hy]
  generalize hqq : (PadicInt.toZModPow (n+1) Y).val / 2^n = q at hw hq
  cases b
  · simp only [Bool.false_eq_true, if_false, zero_mul, add_zero, Bool.false_xor]
    rw [← hY, hw, sheet_eq]
    interval_cases q <;> simp
  · simp only [if_true, one_mul, Bool.true_xor]
    rw [phi_shift (good_neighbor p hp j), ← hY, hw, sheet_eq]
    interval_cases q
    · simp
    · simp only [mul_one, decide_true, Bool.not_true, Bool.false_eq_true, if_false, zero_mul,
        add_zero]
      push_cast; rw [add_assoc, two_pow_succ_zero, add_zero]

include hrev in
theorem reverse_bit_rule (n : ℕ) : reverseBitRule p n := by
  intro t j
  set y := neighbor p n t j with hydef
  set Y := phi (neighborMatrix p j) (t.val : ℤ_[2]) with hY
  obtain ⟨hd, hq⟩ := decomp n Y
  have hw := zmod_of_decomp n _ _ _ hd
  have hy : PadicInt.toZModPow n Y = y := rfl
  rw [hy] at hw
  rw [liftBit_eq, liftBit_eq, ← hY]
  generalize hqq : (PadicInt.toZModPow (n+1) Y).val / 2^n = q at hw hq
  -- the reverse step at level n+1
  have hgood := good_neighbor p hp (reverse p j)
  have key : PadicInt.toZModPow (n+1) (phi (neighborMatrix p (reverse p j)) (y.val : ℤ_[2])) =
      ((t.val + 2^n * q : ℕ) : ZMod (2^(n+1))) := by
    have hrevY : PadicInt.toZModPow (n+1) (phi (neighborMatrix p (reverse p j)) Y) =
        ((t.val : ℕ) : ZMod (2^(n+1))) := by
      rw [hY, phi_rev p hp hrev, map_natCast]
    interval_cases q
    · have hc : PadicInt.toZModPow (n+1) ((y.val : ℕ) : ℤ_[2]) = PadicInt.toZModPow (n+1) Y := by
        rw [hw, map_natCast]; simp only [mul_zero, add_zero]
      rw [phi_congr hgood (n+1) hc, hrevY]; simp only [mul_zero, add_zero]
    · have hc : PadicInt.toZModPow (n+1) (((y.val : ℕ) : ℤ_[2]) + 2^n) =
          PadicInt.toZModPow (n+1) Y := by
        rw [hw, map_add, map_natCast, map_pow, map_ofNat]; push_cast; ring
      have h2 := phi_congr hgood (n+1) hc
      rw [phi_shift hgood, hrevY] at h2
      push_cast
      linear_combination h2 - two_pow_succ_zero n
  rw [key]
  have hlt : t.val + 2^n * q < 2^(n+1) := by
    have := ZMod.val_lt t
    have : 2^(n+1) = 2*2^n := by ring
    interval_cases q <;> omega
  rw [ZMod.val_natCast_of_lt hlt]
  have : (t.val + 2^n * q) / 2^n = q := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (ZMod.val_lt t), zero_add]
  rw [this]
end

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical

lemma two_sqrt_lt (p : ℕ) (hp : admissible p) : 2 * Real.sqrt p < (p + 1 : ℝ) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.1.two_le
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by positivity)
  have h1 : Real.sqrt p ≠ 1 := by
    intro h; rw [h] at hs; linarith
  have : 0 < (Real.sqrt p - 1)^2 := by
    have : Real.sqrt p - 1 ≠ 0 := sub_ne_zero.2 h1
    positivity
  nlinarith

section
variable {V L : Type} [Fintype V] [Fintype L] (G : LabeledGraphData V L)

lemma sum_step_comp (hG : G.Valid) {M : Type} [AddCommMonoid M] (h : V → M) (j : L) :
    ∑ t, h (G.step t j) = ∑ s, h s :=
  Equiv.sum_comp (Equiv.ofBijective _ (hG.2.1 j)) h

lemma row_sum (t : V) : ∑ s, G.matrix t s = (Fintype.card L : ℝ) := by
  unfold LabeledGraphData.matrix
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun j => G.step t j)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]

lemma matrix_symm (hG : G.Valid) (t s : V) : G.matrix t s = G.matrix s t := by
  unfold LabeledGraphData.matrix
  congr 1
  apply Finset.card_bij (fun j _ => G.rev j)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [← hj]; exact hG.2.2 t j
  · intro a _ b _ hab; exact hG.1.injective hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨G.rev b, ?_, hG.1 b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hG.2.2 s b; rw [hb] at this; exact this

end

section
variable (p : ℕ) (hp : admissible p)
  (hlen : (labels p).length = p+1)
  (hrev : ∀ j : Label p, conjugate (generator p j) = generator p (reverse p j) ∨
      conjugate (generator p j) = -generator p (reverse p j))
  (hinv : Function.Involutive (reverse p))
  (hMZ : ∀ n : ℕ, 1 ≤ n → ∀ (lambda : ℂ) (h : Vertex n → ℂ), h ≠ 0 → ∑ t, h t = 0 →
    (∀ t, adjacency p n h t = lambda * h t) → ‖lambda‖ ≤ 2 * Real.sqrt p)
include hp hlen hrev hinv hMZ

lemma card_label : Fintype.card (Label p) = p + 1 := by
  rw [Fintype.card_fin, hlen]

lemma real_spectral (n : ℕ) (hn : 1 ≤ n) (lambda : ℝ) (h : Vertex n → ℝ) (hne : h ≠ 0)
    (heig : ∀ t, adjacencyReal p n h t = lambda * h t) (hlt : lambda < (p+1 : ℝ)) :
    |lambda| ≤ 2 * Real.sqrt p := by
  have hG := graph_valid p hp hrev hinv n
  have hsum : ∑ t, adjacencyReal p n h t = (p+1 : ℝ) * ∑ t, h t := by
    unfold adjacencyReal
    rw [Finset.sum_comm]
    have : ∀ j : Label p, ∑ t, h (neighbor p n t j) = ∑ s, h s :=
      fun j => sum_step_comp (graph p n) hG h j
    simp only [this, Finset.sum_const, Finset.card_univ, card_label p hp hlen hrev hinv hMZ,
      nsmul_eq_mul]
    push_cast; ring
  have hzero : ∑ t, h t = 0 := by
    have : ∑ t, adjacencyReal p n h t = lambda * ∑ t, h t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => heig t)
    have h2 : ((p + 1 : ℝ) - lambda) * ∑ t, h t = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · exact h3
  have := hMZ n hn (lambda : ℂ) (fun t => (h t : ℂ)) ?_ ?_ ?_
  · simpa using this
  · intro h0; apply hne; funext t; have := congrFun h0 t; simpa using this
  · rw [← Complex.ofReal_sum, hzero]; simp
  · intro t
    unfold adjacency LabeledGraphData.adjacency
    have := heig t; unfold adjacencyReal at this
    simp only [graph]
    rw [← Complex.ofReal_mul, ← this, Complex.ofReal_sum]

lemma nonbipartite (n : ℕ) (hn : 1 ≤ n) : (graph p n).NonBipartite := by
  rintro ⟨chi, hchi⟩
  let h : Vertex n → ℝ := fun t => if chi t then 1 else -1
  have hflip : ∀ t j, h (neighbor p n t j) = - h t := by
    intro t j
    have := hchi t j
    simp only [graph] at this
    simp only [h]
    cases hc : chi t <;> cases hc' : chi (neighbor p n t j) <;> simp_all
  have hne : h ≠ 0 := by
    intro h0; have := congrFun h0 0; simp only [h, Pi.zero_apply] at this
    split_ifs at this <;> norm_num at this
  have := real_spectral p hp hlen hrev hinv hMZ n hn (-(p+1 : ℝ)) h hne ?_ ?_
  · rw [abs_neg, abs_of_pos (by positivity)] at this
    linarith [two_sqrt_lt p hp]
  · intro t
    unfold adjacencyReal
    simp only [hflip, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      card_label p hp hlen hrev hinv hMZ, nsmul_eq_mul]
    push_cast; ring
  · have : (0:ℝ) < p + 1 := by positivity
    linarith

lemma connected (n : ℕ) (hn : 1 ≤ n) : (graph p n).Connected := by
  have hG := graph_valid p hp hrev hinv n
  intro t u
  by_contra hcon
  let S : Finset (Vertex n) := Finset.univ.filter (fun x => Relation.ReflTransGen
    (fun x y => ∃ j, (graph p n).step x j = y) t x)
  have hS : ∀ x j, (neighbor p n x j ∈ S ↔ x ∈ S) := by
    intro x j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have := hx.tail (b := neighbor p n x j) (c := x) ⟨reverse p j, step_step p hp hrev n x j⟩
      exact this
    · intro hx; exact hx.tail ⟨j, rfl⟩
  have htS : t ∈ S := by simp [S, Relation.ReflTransGen.refl]
  have huS : u ∉ S := by simp [S, hcon]
  let N : ℂ := (Fintype.card (Vertex n) : ℂ)
  let k : ℂ := (S.card : ℂ)
  let h : Vertex n → ℂ := fun x => (if x ∈ S then N else 0) - k
  have hk : k ≠ 0 := by
    have : 0 < S.card := Finset.card_pos.2 ⟨t, htS⟩
    simp only [k]; exact_mod_cast this.ne'
  have := hMZ n hn (p+1 : ℂ) h ?_ ?_ ?_
  · have h2 : ‖((p:ℂ) + 1)‖ = (p+1 : ℝ) := by
      have : ((p:ℂ) + 1) = (((p+1 : ℝ)) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h2] at this; linarith [two_sqrt_lt p hp]
  · intro h0; have := congrFun h0 u
    simp only [h, huS, if_false, zero_sub, neg_eq_zero, Pi.zero_apply] at this
    exact hk this
  · simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp [N, k]; ring
  · intro x
    unfold adjacency LabeledGraphData.adjacency
    simp only [graph, h, hS, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_label p hp hlen hrev hinv hMZ, nsmul_eq_mul]
    push_cast; ring

end

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical

lemma fiber_card (n : ℕ) (t : Vertex n) : Nat.card {w : Vertex (n+1) // reduction n w = t} = 2 := by
  have e : {w : Vertex (n+1) // reduction n w = t} ≃ Bool :=
    { toFun := fun w => decide (2^n ≤ w.val.val)
      invFun := fun b => ⟨sheet n t b, reduction_sheet n t b⟩
      left_inv := by
        rintro ⟨w, hw⟩
        apply Subtype.ext
        simp only
        conv_rhs => rw [eq_sheet n w, hw]
      right_inv := by
        intro b
        simp only [sheet_val]
        have := ZMod.val_lt t
        cases b <;> simp <;> omega }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

theorem tower_of_children (p : ℕ) (hp : admissible p)
    (hlen : (labels p).length = p+1)
    (hrev : ∀ j : Label p, conjugate (generator p j) = generator p (reverse p j) ∨
      conjugate (generator p j) = -generator p (reverse p j))
    (hinv : Function.Involutive (reverse p))
    (hSE : stronglyExplicit p)
    (hMZ : ∀ n : ℕ, 1 ≤ n → ∀ (lambda : ℂ) (h : Vertex n → ℂ), h ≠ 0 → ∑ t, h t = 0 →
      (∀ t, adjacency p n h t = lambda * h t) → ‖lambda‖ ≤ 2 * Real.sqrt p) :
  (labels p).length = p+1 ∧ Function.Involutive (reverse p) ∧
  stronglyExplicit p ∧ ∀ n : ℕ, 1 ≤ n →
    (graph p n).Valid ∧ Nat.card (Vertex n) = 2^n ∧
    (∀ t : Vertex n, ∑ s : Vertex n, (graph p n).matrix t s = (p+1 : ℝ)) ∧
    (graph p n).Connected ∧ spectralConclusion p n ∧
    (graph p n).TwoCover (graph p (n+1)) (reduction n) ∧
    liftRule p n ∧ reverseBitRule p n := by
  refine ⟨hlen, hinv, hSE, fun n hn => ?_⟩
  have hG := graph_valid p hp hrev hinv n
  refine ⟨hG, Nat.card_zmod _, ?_, connected p hp hlen hrev hinv hMZ n hn, ?_, ?_,
    lift_rule p hp n, reverse_bit_rule p hp hrev n⟩
  · intro t
    rw [row_sum, card_label p hp hlen hrev hinv hMZ]; push_cast; ring
  · exact ⟨matrix_symm _ hG, fun lambda h hne heig hlt =>
      real_spectral p hp hlen hrev hinv hMZ n hn lambda h hne heig hlt,
      nonbipartite p hp hlen hrev hinv hMZ n hn⟩
  · refine ⟨fun t => ⟨sheet n t false, reduction_sheet n t false⟩, rfl,
      fun w j => reduction_neighbor p hp n w j, fun t => fiber_card n t⟩

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Matrix

lemma unitary_dot {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℝ)
    (hU : star U * U = 1) (v : n → ℝ) : (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = v ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
  have : Uᵀ * U = 1 := by
    rw [← hU]; rfl
  rw [this, one_mulVec]

/-- Operator bound for a real symmetric matrix on vectors orthogonal to all eigenvectors with
large eigenvalues. -/
lemma herm_bound {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) (hM : M.IsHermitian)
    (c : ℝ) (x : n → ℝ)
    (hx : ∀ i, c < hM.eigenvalues i ^ 2 → (hM.eigenvectorBasis i : n → ℝ) ⬝ᵥ x = 0) :
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
  set U : Matrix n n ℝ := (hM.eigenvectorUnitary : Matrix n n ℝ)
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self _
  set y := star U *ᵥ x with hy
  have hxU : x = U *ᵥ y := by rw [hy, mulVec_mulVec, hU2, one_mulVec]
  have hyi : ∀ i, y i = (hM.eigenvectorBasis i : n → ℝ) ⬝ᵥ x := by
    intro i; rw [hy]; simp [mulVec, dotProduct, U, star, Matrix.star_apply]
  have hMU : M * U = U * diagonal hM.eigenvalues := by
    ext t i
    have := congrFun (hM.mulVec_eigenvectorBasis i) t
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply, mul_diagonal]
    simp only [U, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [this]; ring
  have hMx : M *ᵥ x = U *ᵥ (diagonal hM.eigenvalues *ᵥ y) := by
    rw [hxU, mulVec_mulVec, hMU, ← mulVec_mulVec]
  rw [hMx, unitary_dot U hU1, hxU, unitary_dot U hU1]
  simp only [dotProduct, mulVec_diagonal, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hc : c < hM.eigenvalues i ^ 2
  · rw [hyi i, hx i hc]; simp
  · push Not at hc
    have := mul_self_nonneg (y i)
    nlinarith

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical Matrix

lemma sheet_lt_iff (n : ℕ) (t : Vertex n) (b : Bool) : (sheet n t b).val < 2^n ↔ b = false := by
  rw [sheet_val]; have := ZMod.val_lt t
  cases b <;> simp <;> omega

/-- The two sheets parametrize level `n+1`. -/
noncomputable def sheetEquiv (n : ℕ) : Vertex n × Bool ≃ Vertex (n+1) where
  toFun x := sheet n x.1 x.2
  invFun w := (reduction n w, decide (2^n ≤ w.val))
  left_inv := by
    rintro ⟨t, b⟩
    simp only [reduction_sheet, Prod.mk.injEq, true_and]
    have := sheet_lt_iff n t b
    cases b <;> simp_all
  right_inv w := (eq_sheet n w).symm

lemma sum_sheets {M : Type} [AddCommMonoid M] (n : ℕ) (F : Vertex (n+1) → M) :
    ∑ w, F w = ∑ t, (F (sheet n t false) + F (sheet n t true)) := by
  rw [← Equiv.sum_comp (sheetEquiv n), Fintype.sum_prod_type]
  simp [sheetEquiv, Fintype.sum_bool, add_comm]

lemma haar_sheet (n : ℕ) (h : (Vertex n → ℝ) × (Vertex n → ℝ)) (t : Vertex n) (b : Bool) :
    haar n h (sheet n t b) = (h.1 t + (if b then -h.2 t else h.2 t)) / Real.sqrt 2 := by
  unfold haar
  rw [reduction_sheet]
  have := sheet_lt_iff n t b
  cases b <;> simp_all

lemma haar_square (n : ℕ) (h : (Vertex n → ℝ) × (Vertex n → ℝ)) :
    countingSquare (n+1) (haar n h) = countingSquare n h.1 + countingSquare n h.2 := by
  unfold countingSquare
  rw [sum_sheets, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro t _
  simp only [haar_sheet, if_true, if_false, Bool.false_eq_true]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp; rw [h2]; ring

lemma haar_bijective (n : ℕ) : Function.Bijective (haar n) := by
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h h' hh
    have e : ∀ t b, haar n h (sheet n t b) = haar n h' (sheet n t b) := fun t b => by rw [hh]
    have e0 := fun t => e t false
    have e1 := fun t => e t true
    simp only [haar_sheet, if_true, if_false, Bool.false_eq_true] at e0 e1
    ext t
    · have := e0 t; have := e1 t; field_simp at *; linarith
    · have := e0 t; have := e1 t; field_simp at *; linarith
  · intro H
    refine ⟨(fun t => (H (sheet n t false) + H (sheet n t true)) / Real.sqrt 2,
      fun t => (H (sheet n t false) - H (sheet n t true)) / Real.sqrt 2), ?_⟩
    funext w
    rw [eq_sheet n w]
    generalize reduction n w = t
    generalize decide (2^n ≤ w.val) = b
    rw [haar_sheet]
    cases b <;> simp only [if_true, if_false, Bool.false_eq_true] <;> field_simp <;> rw [h2] <;> ring

section
variable (p : ℕ) (hp : admissible p)
  (hrev : ∀ j : Label p, conjugate (generator p j) = generator p (reverse p j) ∨
      conjugate (generator p j) = -generator p (reverse p j))
include hp

lemma haar_adjacency (n : ℕ) (h : (Vertex n → ℝ) × (Vertex n → ℝ)) :
    adjacencyReal p (n+1) (haar n h) = haar n (adjacencyReal p n h.1, signedAdjacency p n h.2) := by
  funext w
  rw [eq_sheet n w]
  generalize reduction n w = t
  generalize decide (2^n ≤ w.val) = b
  unfold adjacencyReal
  simp only [lift_rule p hp n t _ b, haar_sheet]
  unfold signedAdjacency signing
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_add_distrib]
  congr 1
  cases b
  · simp only [Bool.false_eq_true, if_false, Bool.false_xor]
    apply Finset.sum_congr rfl; intro j _
    cases liftBit p n t j <;> simp
  · simp only [if_true, Bool.true_xor]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    cases liftBit p n t j <;> simp

end

end RamanujanLiftTower136.Tower

namespace RamanujanLiftTower136.Tower
open Classical Matrix

lemma adj_mulVec (p m : ℕ) (x : Vertex m → ℝ) :
    adjacencyReal p m x = (graph p m).matrix *ᵥ x := by
  funext t
  unfold adjacencyReal LabeledGraphData.matrix
  simp only [mulVec, dotProduct, graph]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun j => neighbor p m t j)
    (f := fun j => x (neighbor p m t j))]
  apply Finset.sum_congr rfl; intro s _
  have : ∀ j ∈ Finset.univ.filter (fun j => neighbor p m t j = s), x (neighbor p m t j) = x s := by
    intro j hj; simp only [Finset.mem_filter] at hj; rw [hj.2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  first
    | (congr!; exact congrArg (fun i => @Finset.filter _ (fun j => neighbor p m t j = s) i) (Subsingleton.elim _ _))
    | (congr!; exact congrArg (fun i => @Finset.filter _ (fun j => neighbor p m t j = s) i Finset.univ) (Subsingleton.elim _ _))
    | (congr!; done)
    | (congr 3; funext j; congr; done)

section
variable (p : ℕ) (hp : admissible p)
  (hlen : (labels p).length = p+1)
  (hrev : ∀ j : Label p, conjugate (generator p j) = generator p (reverse p j) ∨
      conjugate (generator p j) = -generator p (reverse p j))
  (hinv : Function.Involutive (reverse p))
include hp hlen hrev hinv

lemma sum_adj (m : ℕ) (h : Vertex m → ℝ) :
    ∑ t, adjacencyReal p m h t = (p+1 : ℝ) * ∑ t, h t := by
  have hG := graph_valid p hp hrev hinv m
  unfold adjacencyReal
  rw [Finset.sum_comm]
  have : ∀ j : Label p, ∑ t, h (neighbor p m t j) = ∑ s, h s :=
    fun j => sum_step_comp (graph p m) hG h j
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen, nsmul_eq_mul]
  push_cast; ring

variable (m : ℕ) (hm : 1 ≤ m)
  (hMZm : ∀ (lambda : ℂ) (h : Vertex m → ℂ), h ≠ 0 → ∑ t, h t = 0 →
    (∀ t, adjacency p m h t = lambda * h t) → ‖lambda‖ ≤ 2 * Real.sqrt p)
include hMZm

lemma mz_real (lambda : ℝ) (h : Vertex m → ℝ) (hne : h ≠ 0) (hz : ∑ t, h t = 0)
    (heig : ∀ t, adjacencyReal p m h t = lambda * h t) : |lambda| ≤ 2 * Real.sqrt p := by
  have := hMZm (lambda : ℂ) (fun t => (h t : ℂ)) ?_ ?_ ?_
  · simpa using this
  · intro h0; apply hne; funext t; have := congrFun h0 t; simpa using this
  · rw [← Complex.ofReal_sum, hz]; simp
  · intro t
    unfold adjacency LabeledGraphData.adjacency
    have := heig t; unfold adjacencyReal at this
    simp only [graph]
    rw [← Complex.ofReal_mul, ← this, Complex.ofReal_sum]

omit hm in
lemma eig_orth (hM : (graph p m).matrix.IsHermitian) (i : Vertex m)
    (hi : (2 * Real.sqrt p)^2 < hM.eigenvalues i ^ 2) (x : Vertex m → ℝ) (hx : ∑ t, x t = 0) :
    (hM.eigenvectorBasis i : Vertex m → ℝ) ⬝ᵥ x = 0 := by
  set v : Vertex m → ℝ := (hM.eigenvectorBasis i : Vertex m → ℝ) with hv
  set lam := hM.eigenvalues i
  have hsq : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hlt := two_sqrt_lt p hp
  have heig : ∀ t, adjacencyReal p m v t = lam * v t := by
    intro t; rw [adj_mulVec]; have := congrFun (hM.mulVec_eigenvectorBasis i) t
    simpa using this
  have hbig : 2 * Real.sqrt p < |lam| := by
    apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _); rw [sq_abs]; exact hi
  -- v is constant
  have hconst : ∃ μ : ℝ, ∀ t, v t = μ := by
    have hsum := sum_adj p hp hlen hrev hinv m v
    by_cases hl : lam = (p+1 : ℝ)
    · refine ⟨(∑ t, v t) / Fintype.card (Vertex m), ?_⟩
      by_contra hne
      push Not at hne
      set μ := (∑ t, v t) / Fintype.card (Vertex m)
      have hu : (fun t => v t - μ) ≠ 0 := by
        obtain ⟨t, ht⟩ := hne; intro h0; exact ht (sub_eq_zero.1 (congrFun h0 t))
      have hN : (Fintype.card (Vertex m) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have := mz_real p hp hlen hrev hinv m hMZm (p+1) (fun t => v t - μ) hu ?_ ?_
      · rw [abs_of_pos (by positivity)] at this; linarith
      · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp only [μ]; field_simp; ring
      · intro t
        unfold adjacencyReal
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hlen,
          nsmul_eq_mul]
        have := heig t; unfold adjacencyReal at this; rw [this, hl]; push_cast; ring
    · exfalso
      have hz : ∑ t, v t = 0 := by
        have : ∑ t, adjacencyReal p m v t = lam * ∑ t, v t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun t _ => heig t)
        have h2 : ((p + 1 : ℝ) - lam) * ∑ t, v t = 0 := by linarith
        rcases mul_eq_zero.1 h2 with h3 | h3
        · exact absurd (by linarith : lam = (p+1:ℝ)) hl
        · exact h3
      have hv0 : v ≠ 0 := by
        intro h0
        have := (hM.eigenvectorBasis).orthonormal.1 i
        rw [← hv] at *
        have h1 : (hM.eigenvectorBasis i) = 0 := by
          ext t; have := congrFun h0 t; simpa [hv] using this
        rw [h1, norm_zero] at this; exact zero_ne_one this
      have := mz_real p hp hlen hrev hinv m hMZm lam v hv0 hz heig
      linarith
  obtain ⟨μ, hμ⟩ := hconst
  simp only [dotProduct, hμ, ← Finset.mul_sum, hx, mul_zero]

lemma adj_bound (x : Vertex m → ℝ) (hx : ∑ t, x t = 0) :
    countingSquare m (adjacencyReal p m x) ≤ (2 * Real.sqrt p)^2 * countingSquare m x := by
  have hG := graph_valid p hp hrev hinv m
  have hM : (graph p m).matrix.IsHermitian := by
    ext t s; simp [matrix_symm _ hG s t]
  have := herm_bound _ hM ((2 * Real.sqrt p)^2) x
    (fun i hi => eig_orth p hp hlen hrev hinv m hMZm hM i hi x hx)
  unfold countingSquare
  rw [adj_mulVec]
  simpa [dotProduct, pow_two] using this

end

theorem straight_crossed_of_children (p n : ℕ) (hp : admissible p)
    (hlen : (labels p).length = p+1)
    (hrev : ∀ j : Label p, conjugate (generator p j) = generator p (reverse p j) ∨
      conjugate (generator p j) = -generator p (reverse p j))
    (hinv : Function.Involutive (reverse p))
    (hMZ : ∀ (lambda : ℂ) (h : Vertex (n+1) → ℂ), h ≠ 0 → ∑ t, h t = 0 →
      (∀ t, adjacency p (n+1) h t = lambda * h t) → ‖lambda‖ ≤ 2 * Real.sqrt p) :
    liftRule p n ∧ reverseBitRule p n ∧ signedDecomposition p n := by
  refine ⟨lift_rule p hp n, reverse_bit_rule p hp hrev n, haar_bijective n,
    haar_square n, haar_adjacency p hp n, ?_⟩
  intro g
  have hx : ∑ w, haar n (0, g) w = 0 := by
    rw [sum_sheets]; simp only [haar_sheet, if_true, if_false, Bool.false_eq_true]
    apply Finset.sum_eq_zero; intro t _; simp; ring
  have := adj_bound p hp hlen hrev hinv (n+1) hMZ (haar n (0, g)) hx
  rw [haar_adjacency p hp n, haar_square, haar_square] at this
  have h0 : adjacencyReal p n (0 : Vertex n → ℝ) = 0 := by
    funext t; simp [adjacencyReal]
  simp only [h0] at this
  have hc0 : countingSquare n (0 : Vertex n → ℝ) = 0 := by simp [countingSquare]
  rw [hc0, zero_add, zero_add] at this
  exact this

end RamanujanLiftTower136.Tower

open RamanujanLiftTower136.Tower in
theorem solution (p n : ℕ) (hp : admissible p) (hn : 1 ≤ n) :
  liftRule p n ∧ reverseBitRule p n ∧ signedDecomposition p n := by
  obtain ⟨-, hNG⟩ := computing_generators
  obtain ⟨hlen, -, -, hrev, hinv, -⟩ := hNG p hp
  exact straight_crossed_of_children p n hp hlen hrev hinv
    (fun lambda h hne hz he => mean_zero_spectral_bound p (n+1) hp (by omega) lambda h hne hz he)
