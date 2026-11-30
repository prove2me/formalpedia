-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.dyadic_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:00:25.707685+00:00
-- url     : https://prove2.me/submissions/00a81638-7757-41c7-a2b0-e67d0198be22

import Definitions.hex_00.hex_90.Def_RamanujanLiftTower136_Tower_Graphs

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

open RamanujanLiftTower136.Tower in
theorem solution (p : ℕ) (hp : admissible p) (j : Label p)
    (t u : ℤ_[2]) (htu : t ≠ u) :
  phi (neighborMatrix p j) t ≠ phi (neighborMatrix p j) u ∧
  (phi (neighborMatrix p j) t - phi (neighborMatrix p j) u).valuation = (t-u).valuation :=
  dyadic_isometry' p hp j t u htu
