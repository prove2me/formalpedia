-- Prove2me | solution 1 for ConstructiveMOE.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:10:36.397768+00:00
-- url     : https://prove2.me/submissions/8c30a48f-510c-4db4-8e59-176281726004

import Mathlib
import Definitions.hex_b1.hex_e6.Def_ConstructiveMOE_Net
import Definitions.hex_86.hex_8b.Def_ConstructiveMOE_Entropy
import Definitions.hex_34.hex_27.Def_ConstructiveMOE_Params11
import Definitions.hex_3c.hex_d9.Def_ConstructiveMOE_Damping
import Theorems.hex_d0.hex_37.Thm_ConstructiveMOE_proposition_4_2
import Theorems.hex_3e.hex_34.Thm_ConstructiveMOE_proposition_4_3
import Theorems.hex_c9.hex_d4.Thm_ConstructiveMOE_lemma_3_2

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Matrix
open scoped MatrixGroups ComplexOrder

namespace CSL

variable (n : ℕ)

instance npow_neZero : NeZero (2 ^ n) := ⟨by positivity⟩

lemma two_dvd (hn : 1 ≤ n) : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)

/-- reduction modulo `2` -/
noncomputable def phi (hn : 1 ≤ n) : ZMod (2 ^ n) →+* ZMod 2 := ZMod.castHom (two_dvd n hn) (ZMod 2)

lemma phi_apply (hn : 1 ≤ n) (a : ZMod (2 ^ n)) : phi n hn a = ((a.val : ℕ) : ZMod 2) := by
  show ZMod.cast a = _
  exact ZMod.cast_eq_val a

lemma isUnit_of_phi (hn : 1 ≤ n) (a : ZMod (2 ^ n)) (h : phi n hn a ≠ 0) : IsUnit a := by
  rw [phi_apply] at h
  have hodd : ¬ 2 ∣ a.val := by
    intro hd; apply h; exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hc : Nat.Coprime a.val (2 ^ n) := by
    apply Nat.Coprime.pow_right
    exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd))
  have := (ZMod.isUnit_iff_coprime a.val (2 ^ n)).mpr hc
  rwa [ZMod.natCast_zmod_val] at this

lemma phi_cases (hn : 1 ≤ n) (a : ZMod (2 ^ n)) : phi n hn a = 0 ∨ phi n hn a = 1 := by
  generalize phi n hn a = x
  fin_cases x
  · left; rfl
  · right; rfl

lemma card_ker (hn : 1 ≤ n) :
    (Finset.univ.filter (fun a : ZMod (2 ^ n) => phi n hn a = 0)).card = 2 ^ (n - 1) := by
  set K := Finset.univ.filter (fun a : ZMod (2 ^ n) => phi n hn a = 0)
  set K' := Finset.univ.filter (fun a : ZMod (2 ^ n) => ¬ phi n hn a = 0)
  have hsum : K.card + K'.card = 2 ^ n := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  have heq : K.card = K'.card := by
    apply Finset.card_bij (fun a _ => a + 1)
    · intro a ha
      simp only [K, K', Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [map_add, ha, map_one]; decide
    · intro a _ b _ h; simpa using h
    · intro b hb
      refine ⟨b - 1, ?_, by ring⟩
      simp only [K, K', Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [map_sub, map_one]
      rcases phi_cases n hn b with h | h
      · exact absurd h hb
      · rw [h]; decide
  have h2 : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

lemma card_det_fiber (hn : 1 ≤ n) (a c : ZMod (2 ^ n)) :
    (Finset.univ.filter (fun bd : ZMod (2 ^ n) × ZMod (2 ^ n) => a * bd.2 - bd.1 * c = 1)).card =
      if phi n hn a = 0 ∧ phi n hn c = 0 then 0 else 2 ^ n := by
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro bd _ hbd
    have := congrArg (phi n hn) hbd
    rw [map_sub, map_mul, map_mul, h.1, h.2, map_one] at this
    simp at this
  · rw [not_and_or] at h
    rcases h with ha | hc
    · obtain ⟨u, hu⟩ := isUnit_of_phi n hn a ha
      have : (Finset.univ.filter (fun bd : ZMod (2 ^ n) × ZMod (2 ^ n) => a * bd.2 - bd.1 * c = 1)) =
          Finset.univ.image (fun b : ZMod (2 ^ n) => (b, (u⁻¹ : (ZMod (2 ^ n))ˣ) * (1 + b * c))) := by
        ext ⟨b, d⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro h; refine ⟨b, rfl, ?_⟩
          rw [← hu] at h
          rw [show (1 : ZMod (2 ^ n)) + b * c = u * d by rw [← h]; ring]
          simp
        · rintro ⟨b', rfl, rfl⟩
          rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]; ring
      rw [this, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).1), Finset.card_univ, ZMod.card]
    · obtain ⟨u, hu⟩ := isUnit_of_phi n hn c hc
      have : (Finset.univ.filter (fun bd : ZMod (2 ^ n) × ZMod (2 ^ n) => a * bd.2 - bd.1 * c = 1)) =
          Finset.univ.image (fun d : ZMod (2 ^ n) => ((u⁻¹ : (ZMod (2 ^ n))ˣ) * (a * d - 1), d)) := by
        ext ⟨b, d⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro h; refine ⟨d, ?_, rfl⟩
          rw [← hu] at h
          rw [show a * d - 1 = b * u by rw [← h]; ring]
          rw [mul_comm b, ← mul_assoc, Units.inv_mul, one_mul]
        · rintro ⟨d', rfl, rfl⟩
          rw [← hu, mul_comm _ (u : ZMod (2 ^ n)), ← mul_assoc, Units.mul_inv, one_mul]; ring
      rw [this, Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2), Finset.card_univ, ZMod.card]

end CSL

namespace CSL

variable (n : ℕ)

/-- matrices as quadruples `((a, c), (b, d))` -/
def quadEquiv (R : Type) : Matrix (Fin 2) (Fin 2) R ≃ (R × R) × (R × R) where
  toFun M := ((M 0 0, M 1 0), (M 0 1, M 1 1))
  invFun x := !![x.1.1, x.2.1; x.1.2, x.2.2]
  left_inv M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv x := by rfl

lemma card_SL (hn : 1 ≤ n) : Fintype.card (SL(2, ZMod (2 ^ n))) = 3 * 2 ^ (3 * n - 2) := by
  classical
  have h1 : Fintype.card (SL(2, ZMod (2 ^ n))) =
      (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ n)) => M.det = 1)).card := by
    rw [← Fintype.card_subtype]
    rfl
  have h2 : (Finset.univ.filter (fun M : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ n)) => M.det = 1)).card =
      (Finset.univ.filter (fun x : (ZMod (2 ^ n) × ZMod (2 ^ n)) × (ZMod (2 ^ n) × ZMod (2 ^ n)) =>
        x.1.1 * x.2.2 - x.2.1 * x.1.2 = 1)).card := by
    apply Finset.card_bij (fun M _ => quadEquiv (ZMod (2 ^ n)) M)
    · intro M hM
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
      rw [Matrix.det_fin_two] at hM
      rw [← hM]
      rfl
    · intro M _ M' _ h; exact (quadEquiv _).injective h
    · intro x hx
      refine ⟨(quadEquiv _).symm x, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [Matrix.det_fin_two]
      simp only [quadEquiv, Equiv.coe_fn_symm_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const]
      exact hx
  have h3 : (Finset.univ.filter (fun x : (ZMod (2 ^ n) × ZMod (2 ^ n)) × (ZMod (2 ^ n) × ZMod (2 ^ n)) =>
        x.1.1 * x.2.2 - x.2.1 * x.1.2 = 1)).card =
      ∑ ac : ZMod (2 ^ n) × ZMod (2 ^ n), (if phi n hn ac.1 = 0 ∧ phi n hn ac.2 = 0 then 0 else 2 ^ n) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro ac _
    rw [← card_det_fiber n hn ac.1 ac.2, Finset.card_filter]
  set K := (Finset.univ.filter (fun a : ZMod (2 ^ n) => phi n hn a = 0)).card with hK
  have h4 : ∑ ac : ZMod (2 ^ n) × ZMod (2 ^ n), (if phi n hn ac.1 = 0 ∧ phi n hn ac.2 = 0 then 0 else 2 ^ n) =
      2 ^ n * (2 ^ n * 2 ^ n - K * K) := by
    have e1 : ∑ ac : ZMod (2 ^ n) × ZMod (2 ^ n), (if phi n hn ac.1 = 0 ∧ phi n hn ac.2 = 0 then 0 else 2 ^ n) =
        ∑ ac : ZMod (2 ^ n) × ZMod (2 ^ n), 2 ^ n * (if phi n hn ac.1 = 0 ∧ phi n hn ac.2 = 0 then 0 else 1) := by
      apply Finset.sum_congr rfl; intro ac _; split_ifs <;> simp
    rw [e1, ← Finset.mul_sum]
    congr 1
    have e2 : ∑ ac : ZMod (2 ^ n) × ZMod (2 ^ n), (if phi n hn ac.1 = 0 ∧ phi n hn ac.2 = 0 then 0 else 1) =
        (Finset.univ.filter (fun ac : ZMod (2 ^ n) × ZMod (2 ^ n) =>
          ¬ (phi n hn ac.1 = 0 ∧ phi n hn ac.2 = 0))).card := by
      rw [Finset.card_filter]; apply Finset.sum_congr rfl; intro ac _; split_ifs <;> simp_all
    rw [e2]
    have e3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (2 ^ n) × ZMod (2 ^ n))))
      (p := fun ac => phi n hn ac.1 = 0 ∧ phi n hn ac.2 = 0)
    have e4 : (Finset.univ.filter (fun ac : ZMod (2 ^ n) × ZMod (2 ^ n) =>
        phi n hn ac.1 = 0 ∧ phi n hn ac.2 = 0)).card = K * K := by
      rw [hK, ← Finset.card_product]
      congr 1
      ext ⟨a, c⟩; simp
    rw [e4, Finset.card_univ, Fintype.card_prod, ZMod.card] at e3
    omega
  rw [h1, h2, h3, h4, hK, card_ker n hn]
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show 3 * (t + 1) - 2 = 3 * t + 1 by omega]
  have e : 2 ^ (t + 1) * 2 ^ (t + 1) - 2 ^ t * 2 ^ t = 3 * (2 ^ t * 2 ^ t) := by
    rw [pow_succ]; ring_nf; omega
  rw [e]
  ring

end CSL

namespace NET

open ConstructiveMOE

section

variable {k : ℕ}

lemma sum_split {R : Type*} [AddCommMonoid R] (f : Fin k × Fin k → R) :
    ∑ x, f x = ∑ p : Pairs (Fin k), (f p.1 + f (p.1.2, p.1.1)) + ∑ i, f (i, i) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin k × Fin k => x.1 < x.2)]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun x : Fin k × Fin k => ¬ x.1 < x.2)
    (fun x : Fin k × Fin k => x.2 < x.1)]
  rw [Finset.sum_add_distrib, add_assoc]
  congr 1
  · rw [Finset.sum_subtype (Finset.univ.filter fun x : Fin k × Fin k => x.1 < x.2) (p := fun x => x.1 < x.2)
      (fun x => by simp)]
  · congr 1
    · refine Finset.sum_bij' (fun x hx => ⟨(x.2, x.1), ?_⟩) (fun p _ => (p.1.2, p.1.1)) ?_ ?_ ?_ ?_ ?_
      · simp only [Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact hx.2
      · intro x hx; simp
      · intro p _; simp only [Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨not_lt.mpr p.2.le, p.2⟩
      · intro x _; rfl
      · intro p _; rfl
      · intro x _; rfl
    · refine Finset.sum_bij' (fun x _ => x.1) (fun i _ => (i, i)) ?_ ?_ ?_ ?_ ?_
      · intro x _; simp
      · intro i _; simp
      · intro x hx
        simp only [Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        exact Prod.ext rfl (le_antisymm hx.2 hx.1)
      · intro i _; rfl
      · intro x hx
        simp only [Finset.filter_filter, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        have : x.1 = x.2 := le_antisymm hx.2 hx.1
        show f x = f (x.1, x.1)
        rw [show (x.1, x.1) = x from Prod.ext rfl this]

lemma card_pairs : 2 * Fintype.card (Pairs (Fin k)) = k * (k - 1) := by
  have h := sum_split (k := k) (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_prod,
    Fintype.card_fin] at h
  have : Fintype.card (Pairs (Fin k)) * 2 + k = k * k := by
    rw [h]
  have hk : k * k = k * (k - 1) + k := by
    cases k with
    | zero => simp
    | succ n => simp; ring
  omega


/-- the matrix with coordinates `c₁, c₂` in the basis `E^R, E^I` -/
noncomputable def Mc (c1 c2 : Pairs (Fin k) → ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  ∑ p : Pairs (Fin k), (c1 p • ER p.1.1 p.1.2 + c2 p • EI p.1.1 p.1.2)

lemma Mc_entry (c1 c2 : Pairs (Fin k) → ℂ) (p : Pairs (Fin k)) :
    Mc c1 c2 p.1.1 p.1.2 = (c1 p + c2 p * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) ∧
    Mc c1 c2 p.1.2 p.1.1 = (c1 p - c2 p * Complex.I) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  have hne : p.1.1 ≠ p.1.2 := p.2.ne
  have other : ∀ p' : Pairs (Fin k), p' ≠ p →
      ¬ (p'.1.1 = p.1.1 ∧ p'.1.2 = p.1.2) ∧ ¬ (p'.1.2 = p.1.1 ∧ p'.1.1 = p.1.2) ∧
      ¬ (p'.1.1 = p.1.2 ∧ p'.1.2 = p.1.1) ∧ ¬ (p'.1.2 = p.1.2 ∧ p'.1.1 = p.1.1) := by
    intro p' hp'
    have e1 : ¬ (p'.1.1 = p.1.1 ∧ p'.1.2 = p.1.2) := fun h => hp' (Subtype.ext (Prod.ext h.1 h.2))
    have e2 : ¬ (p'.1.2 = p.1.1 ∧ p'.1.1 = p.1.2) := by
      intro h
      have h3 : p.1.2 < p.1.1 := by have := p'.2; rw [h.1, h.2] at this; exact this
      exact lt_asymm p.2 h3
    refine ⟨e1, e2, fun h => e2 ⟨h.2, h.1⟩, fun h => e1 ⟨h.2, h.1⟩⟩
  constructor
  · unfold Mc
    rw [Matrix.sum_apply, Finset.sum_eq_single p]
    · simp only [ER, EI, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
      have h2 : ¬ (p.1.2 = p.1.1 ∧ p.1.1 = p.1.2) := fun h => hne h.2
      simp only [and_self, if_true, h2, if_false]
      field_simp
      ring
    · intro p' _ hp'
      obtain ⟨e1, e2, _, _⟩ := other p' hp'
      simp only [ER, EI, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
      simp [e1, e2]
    · simp
  · unfold Mc
    rw [Matrix.sum_apply, Finset.sum_eq_single p]
    · simp only [ER, EI, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
      have h2 : ¬ (p.1.1 = p.1.2 ∧ p.1.2 = p.1.1) := fun h => hne h.1
      simp only [and_self, if_true, h2, if_false]
      field_simp
      ring
    · intro p' _ hp'
      obtain ⟨_, _, e3, e4⟩ := other p' hp'
      simp only [ER, EI, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
      simp [e3, e4]
    · simp

lemma Mc_diag (c1 c2 : Pairs (Fin k) → ℂ) (i : Fin k) : Mc c1 c2 i i = 0 := by
  unfold Mc
  rw [Matrix.sum_apply]
  apply Finset.sum_eq_zero; intro p _
  have hne : p.1.1 ≠ p.1.2 := p.2.ne
  simp only [ER, EI, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul]
  split_ifs with h1 h2 <;> simp_all

/-- real coordinates -/
lemma hs_Mc_real (w : Pairs (Fin k) → ℝ × ℝ) :
    hsNorm (Mc (fun p => ((w p).1 : ℂ)) (fun p => ((w p).2 : ℂ))) ^ 2 = ∑ p, ((w p).1 ^ 2 + (w p).2 ^ 2) := by
  unfold hsNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))]
  rw [← Fintype.sum_prod_type' (fun i j => ‖Mc (fun p => ((w p).1 : ℂ)) (fun p => ((w p).2 : ℂ)) i j‖ ^ 2)]
  rw [sum_split (fun x : Fin k × Fin k => ‖Mc (fun p => ((w p).1 : ℂ)) (fun p => ((w p).2 : ℂ)) x.1 x.2‖ ^ 2)]
  simp only [Mc_diag, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl; intro p _
  obtain ⟨e1, e2⟩ := Mc_entry (fun p => ((w p).1 : ℂ)) (fun p => ((w p).2 : ℂ)) p
  rw [e1, e2]
  rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, div_pow,
    Real.sq_sqrt (by norm_num), Complex.sq_norm, Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [show ((w p).1 : ℂ) - ((w p).2 : ℂ) * Complex.I = ((w p).1 : ℂ) + ((-(w p).2 : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.normSq_add_mul_I]
  ring

end

end NET

namespace NET

open ConstructiveMOE

section net

variable {k : ℕ}

noncomputable def toE (w : Pairs (Fin k) → ℝ × ℝ) : EuclideanSpace ℝ (Pairs (Fin k) × Fin 2) :=
  WithLp.toLp 2 (fun x => if x.2 = 0 then (w x.1).1 else (w x.1).2)

lemma toE_norm_sq (w : Pairs (Fin k) → ℝ × ℝ) : ‖toE w‖ ^ 2 = ∑ p, ((w p).1 ^ 2 + (w p).2 ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro p _
  rw [Fin.sum_univ_two]
  simp [toE]

lemma toE_sub (w w' : Pairs (Fin k) → ℝ × ℝ) : toE w - toE w' = toE (fun p => ((w p).1 - (w' p).1, (w p).2 - (w' p).2)) := by
  ext x; simp only [toE, PiLp.sub_apply, WithLp.ofLp_toLp]; split_ifs <;> rfl

lemma toE_smul (c : ℝ) (w : Pairs (Fin k) → ℝ × ℝ) : c • toE w = toE (fun p => (c * (w p).1, c * (w p).2)) := by
  ext x; simp only [toE, PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul]; split_ifs <;> rfl

lemma Mc_sub_smul (c1 c2 d1 d2 : Pairs (Fin k) → ℂ) (t : ℂ) :
    Mc c1 c2 - t • Mc d1 d2 = Mc (fun p => c1 p - t * d1 p) (fun p => c2 p - t * d2 p) := by
  unfold Mc
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro p _
  rw [smul_add, smul_smul, smul_smul, sub_smul, sub_smul]
  abel

lemma A_eq_Mc (A : Matrix (Fin k) (Fin k) ℂ) (hH : A.IsHermitian) (hd : ∀ i, A i i = 0) :
    A = Mc (fun p => ((Real.sqrt 2 * (A p.1.1 p.1.2).re : ℝ) : ℂ))
      (fun p => ((Real.sqrt 2 * (A p.1.1 p.1.2).im : ℝ) : ℂ)) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.sqrt 2 ≠ 0)
  ext i j
  rcases lt_trichotomy i j with h | h | h
  · obtain ⟨e1, _⟩ := Mc_entry (fun p => ((Real.sqrt 2 * (A p.1.1 p.1.2).re : ℝ) : ℂ))
      (fun p => ((Real.sqrt 2 * (A p.1.1 p.1.2).im : ℝ) : ℂ)) ⟨(i, j), h⟩
    simp only at e1
    rw [e1]
    field_simp
    push_cast
    rw [mul_assoc, ← mul_add, mul_comm]
    congr 1
    exact (Complex.re_add_im (A i j)).symm
  · subst h; rw [hd, Mc_diag]
  · obtain ⟨_, e2⟩ := Mc_entry (fun p => ((Real.sqrt 2 * (A p.1.1 p.1.2).re : ℝ) : ℂ))
      (fun p => ((Real.sqrt 2 * (A p.1.1 p.1.2).im : ℝ) : ℂ)) ⟨(j, i), h⟩
    simp only at e2
    rw [e2]
    have hji : A i j = star (A j i) := by
      have := congrFun (congrFun hH i) j
      rw [Matrix.conjTranspose_apply] at this
      exact this.symm
    rw [hji]
    field_simp
    push_cast
    rw [show (Real.sqrt 2 : ℂ) * ((A j i).re : ℂ) - (Real.sqrt 2 : ℂ) * ((A j i).im : ℂ) * Complex.I =
      (Real.sqrt 2 : ℂ) * (((A j i).re : ℂ) - ((A j i).im : ℂ) * Complex.I) by ring]
    rw [mul_comm]
    congr 1
    apply Complex.ext <;> simp

end net

end NET

namespace NET

open ConstructiveMOE

section net2

variable {k : ℕ}

lemma round_bound (x : ℝ) (η : ℕ) (hx : |x| ≤ η) : -(η : ℤ) ≤ round x ∧ round x ≤ η := by
  have h := abs_sub_round x
  rw [abs_le] at h hx
  constructor
  · have : (-(η : ℝ)) - 1 / 2 ≤ (round x : ℝ) := by linarith
    have h2 : (-(η : ℤ) : ℝ) - 1 < (round x : ℝ) := by push_cast; linarith
    have h3 : -(η : ℤ) - 1 < round x := by exact_mod_cast h2
    omega
  · have h2 : (round x : ℝ) < (η : ℤ) + 1 := by push_cast; linarith
    have h3 : round x < (η : ℤ) + 1 := by exact_mod_cast h2
    omega

lemma isEpsNet (η : ℕ) (hη : Real.sqrt ((k * (k - 1) : ℕ) : ℝ) < η) :
    IsEpsNet (Fin k) η (Real.sqrt ((k * (k - 1) : ℕ) : ℝ) / η) := by
  intro A ⟨hH, hn1, hd⟩
  set r : ℝ := ((k * (k - 1) : ℕ) : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hηpos : (0 : ℝ) < η := lt_of_le_of_lt (Real.sqrt_nonneg _) hη
  set v : Pairs (Fin k) → ℝ × ℝ := fun p => (Real.sqrt 2 * (A p.1.1 p.1.2).re, Real.sqrt 2 * (A p.1.1 p.1.2).im)
    with hv
  have hA : A = Mc (fun p => (((v p).1 : ℝ) : ℂ)) (fun p => (((v p).2 : ℝ) : ℂ)) := A_eq_Mc A hH hd
  have hv1 : ∑ p, ((v p).1 ^ 2 + (v p).2 ^ 2) = 1 := by
    rw [← hs_Mc_real v, ← hA, hn1]; norm_num
  have hcoord : ∀ p, |(v p).1| ≤ 1 ∧ |(v p).2| ≤ 1 := by
    intro p
    have hle : (v p).1 ^ 2 + (v p).2 ^ 2 ≤ 1 := by
      rw [← hv1]
      exact Finset.single_le_sum (f := fun p => (v p).1 ^ 2 + (v p).2 ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ p)
    constructor
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((v p).2)]
    · rw [abs_le]; constructor <;> nlinarith [sq_nonneg ((v p).1)]
  set q : Pairs (Fin k) → ℤ × ℤ := fun p => (round ((η : ℝ) * (v p).1), round ((η : ℝ) * (v p).2)) with hq
  set w : Pairs (Fin k) → ℝ × ℝ := fun p => (((q p).1 : ℝ), ((q p).2 : ℝ)) with hw
  have hbox : ∀ p, (q p).1 ∈ Finset.Icc (-(η : ℤ)) η ∧ (q p).2 ∈ Finset.Icc (-(η : ℤ)) η := by
    intro p
    have b1 : |(η : ℝ) * (v p).1| ≤ η := by
      rw [abs_mul, abs_of_nonneg hηpos.le]; nlinarith [(hcoord p).1, abs_nonneg ((v p).1)]
    have b2 : |(η : ℝ) * (v p).2| ≤ η := by
      rw [abs_mul, abs_of_nonneg hηpos.le]; nlinarith [(hcoord p).2, abs_nonneg ((v p).2)]
    exact ⟨Finset.mem_Icc.mpr (round_bound _ η b1), Finset.mem_Icc.mpr (round_bound _ η b2)⟩
  -- the Euclidean picture
  set V := toE v
  set Wv := toE w
  have hV : ‖V‖ = 1 := by
    have := toE_norm_sq v; rw [hv1] at this
    nlinarith [norm_nonneg V]
  set δ := Real.sqrt r / 2 with hδ
  have herr : ‖(η : ℝ) • V - Wv‖ ≤ δ := by
    rw [toE_smul, toE_sub]
    have hsq := toE_norm_sq (fun p => ((η : ℝ) * (v p).1 - (w p).1, (η : ℝ) * (v p).2 - (w p).2))
    have hb : ∑ p : Pairs (Fin k), (((η : ℝ) * (v p).1 - (w p).1) ^ 2 + ((η : ℝ) * (v p).2 - (w p).2) ^ 2) ≤
        r / 4 := by
      have e : ∀ p : Pairs (Fin k), (((η : ℝ) * (v p).1 - (w p).1) ^ 2 + ((η : ℝ) * (v p).2 - (w p).2) ^ 2) ≤
          1 / 2 := by
        intro p
        have h1 := abs_sub_round ((η : ℝ) * (v p).1)
        have h2 := abs_sub_round ((η : ℝ) * (v p).2)
        have e1 : ((η : ℝ) * (v p).1 - (w p).1) ^ 2 ≤ 1 / 4 := by
          have : |(η : ℝ) * (v p).1 - (w p).1| ≤ 1 / 2 := h1
          nlinarith [abs_nonneg ((η : ℝ) * (v p).1 - (w p).1), sq_abs ((η : ℝ) * (v p).1 - (w p).1)]
        have e2 : ((η : ℝ) * (v p).2 - (w p).2) ^ 2 ≤ 1 / 4 := by
          have : |(η : ℝ) * (v p).2 - (w p).2| ≤ 1 / 2 := h2
          nlinarith [abs_nonneg ((η : ℝ) * (v p).2 - (w p).2), sq_abs ((η : ℝ) * (v p).2 - (w p).2)]
        linarith
      calc _ ≤ ∑ _p : Pairs (Fin k), (1 / 2 : ℝ) := Finset.sum_le_sum (fun p _ => e p)
        _ = (Fintype.card (Pairs (Fin k)) : ℝ) / 2 := by rw [Finset.sum_const, Finset.card_univ]; ring
        _ = r / 4 := by
          have := card_pairs (k := k)
          rw [hr]
          have h2 : (2 * Fintype.card (Pairs (Fin k)) : ℕ) = k * (k - 1) := this
          have : ((k * (k - 1) : ℕ) : ℝ) = 2 * (Fintype.card (Pairs (Fin k)) : ℝ) := by
            rw [← h2]; push_cast; ring
          rw [this]; ring
    have h4 : ‖toE (fun p => ((η : ℝ) * (v p).1 - (w p).1, (η : ℝ) * (v p).2 - (w p).2))‖ ^ 2 ≤ δ ^ 2 := by
      rw [hsq, hδ, div_pow, Real.sq_sqrt hr0]; linarith
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  set N := ‖Wv‖ with hN
  have hNlow : (η : ℝ) - δ ≤ N := by
    have h1 : ‖(η : ℝ) • V‖ = η := by rw [norm_smul, hV, mul_one, Real.norm_of_nonneg hηpos.le]
    have h2 := norm_sub_norm_le ((η : ℝ) • V) Wv
    rw [h1] at h2
    linarith
  have hδη : δ < η := by
    rw [hδ]; have := Real.sqrt_nonneg r; linarith
  have hNpos : 0 < N := by linarith [hδη, hNlow, (by positivity : (0 : ℝ) ≤ δ)]
  -- q is a net point
  have hq0 : q ≠ 0 := by
    intro h0
    have : Wv = 0 := by
      ext x
      simp only [Wv, toE, hw, PiLp.zero_apply, WithLp.ofLp_toLp]
      have hp := congrFun h0 x.1
      simp only [Pi.zero_apply] at hp
      rw [hp]; split_ifs <;> simp
    rw [hN, this, norm_zero] at hNpos
    exact lt_irrefl _ hNpos
  have hqbox : q ∈ qBox (Fin k) η := by
    rw [qBox, Finset.mem_erase]
    refine ⟨hq0, ?_⟩
    rw [Fintype.mem_piFinset]
    intro p
    exact Finset.mem_product.mpr (hbox p)
  refine ⟨q, hqbox, ?_⟩
  -- the distance
  have hNS : Real.sqrt (∑ p, (((q p).1 : ℝ) ^ 2 + ((q p).2 : ℝ) ^ 2)) = N := by
    rw [hN, ← Real.sqrt_sq (norm_nonneg Wv), toE_norm_sq]
  have hAq : Aq q = ((N : ℝ) : ℂ)⁻¹ • Mc (fun p => (((w p).1 : ℝ) : ℂ)) (fun p => (((w p).2 : ℝ) : ℂ)) := by
    unfold Aq Mc
    rw [hNS]
    congr 1
  rw [hA, hAq, Mc_sub_smul]
  set u : Pairs (Fin k) → ℝ × ℝ := fun p => ((v p).1 - N⁻¹ * (w p).1, (v p).2 - N⁻¹ * (w p).2) with hu
  have hMu : Mc (fun p => (((v p).1 : ℝ) : ℂ) - ((N : ℝ) : ℂ)⁻¹ * (((w p).1 : ℝ) : ℂ))
      (fun p => (((v p).2 : ℝ) : ℂ) - ((N : ℝ) : ℂ)⁻¹ * (((w p).2 : ℝ) : ℂ)) =
      Mc (fun p => (((u p).1 : ℝ) : ℂ)) (fun p => (((u p).2 : ℝ) : ℂ)) := by
    congr 1 <;> funext p <;> simp [hu]
  rw [hMu]
  have hhs := hs_Mc_real u
  have hu_eq : toE u = V - N⁻¹ • Wv := by
    rw [toE_smul, toE_sub]
  have hnorm : hsNorm (Mc (fun p => (((u p).1 : ℝ) : ℂ)) (fun p => (((u p).2 : ℝ) : ℂ))) = ‖V - N⁻¹ • Wv‖ := by
    rw [← hu_eq]
    have h1 := toE_norm_sq u
    rw [← h1] at hhs
    have hn0 : 0 ≤ hsNorm (Mc (fun p => (((u p).1 : ℝ) : ℂ)) (fun p => (((u p).2 : ℝ) : ℂ))) := Real.sqrt_nonneg _
    nlinarith [norm_nonneg (toE u), sq_nonneg (hsNorm (Mc (fun p => (((u p).1 : ℝ) : ℂ)) (fun p => (((u p).2 : ℝ) : ℂ))) - ‖toE u‖),
      sq_nonneg (hsNorm (Mc (fun p => (((u p).1 : ℝ) : ℂ)) (fun p => (((u p).2 : ℝ) : ℂ))) + ‖toE u‖)]
  rw [hnorm]
  -- triangle inequality
  have e : V - N⁻¹ • Wv = (η : ℝ)⁻¹ • ((η : ℝ) • V - Wv) + ((η : ℝ)⁻¹ - N⁻¹) • Wv := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hηpos.ne', one_smul, sub_smul]; abel
  rw [e]
  have t1 : ‖(η : ℝ)⁻¹ • ((η : ℝ) • V - Wv)‖ ≤ δ / η := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right herr hηpos.le
  have t2 : ‖((η : ℝ)⁻¹ - N⁻¹) • Wv‖ ≤ δ / η := by
    rw [norm_smul, ← hN]
    have : |N - η| ≤ δ := by
      have h1 : ‖(η : ℝ) • V‖ = η := by rw [norm_smul, hV, mul_one, Real.norm_of_nonneg hηpos.le]
      have h2 := abs_norm_sub_norm_le Wv ((η : ℝ) • V)
      rw [h1, norm_sub_rev] at h2
      linarith [h2, herr]
    have e2 : ‖(η : ℝ)⁻¹ - N⁻¹‖ * N = |N - η| / η := by
      rw [Real.norm_eq_abs]
      rw [show (η : ℝ)⁻¹ - N⁻¹ = (N - η) / (η * N) by field_simp]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < η * N)]
      field_simp
    rw [e2]
    exact div_le_div_of_nonneg_right this hηpos.le
  calc _ ≤ ‖(η : ℝ)⁻¹ • ((η : ℝ) • V - Wv)‖ + ‖((η : ℝ)⁻¹ - N⁻¹) • Wv‖ := norm_add_le _ _
    _ ≤ δ / η + δ / η := add_le_add t1 t2
    _ = Real.sqrt r / η := by rw [hδ]; ring

end net2

end NET

namespace T11

open ConstructiveMOE

lemma bell_pure_apply {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] (a c b e : n) :
    pureState (bellVec n) (a, c) (b, e) = if a = c ∧ b = e then ((Fintype.card n : ℂ))⁻¹ else 0 := by
  unfold pureState bellVec
  rw [vecMulVec_apply, Pi.star_apply]
  set Dr : ℝ := (Fintype.card n : ℝ) with hDr
  have hD : (0 : ℝ) < Dr := by rw [hDr]; exact_mod_cast Fintype.card_pos
  dsimp only
  by_cases h1 : a = c
  · by_cases h2 : b = e
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, star_inv₀, Complex.star_def, Complex.conj_ofReal,
        ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hD.le, hDr]
      push_cast; rfl
    · rw [if_pos h1, if_neg h2, if_neg (show ¬(a = c ∧ b = e) from fun h => h2 h.2)]; simp
  · rw [if_neg h1, if_neg (show ¬(a = c ∧ b = e) from fun h => h1 h.1)]; simp

lemma bell_density {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    IsDensity (pureState (bellVec n)) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag]
  have : ∀ x y : n, pureState (bellVec n) (x, y) (x, y) = if x = y then ((Fintype.card n : ℂ))⁻¹ else 0 := by
    intro x y; rw [bell_pure_apply]; simp
  simp_rw [this]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  field_simp

lemma density_nonempty {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n] :
    Nonempty {ρ : Matrix n n ℂ // IsDensity ρ} := by
  obtain ⟨g⟩ := (inferInstance : Nonempty n)
  refine ⟨⟨pureState (Pi.single g 1), Matrix.posSemidef_vecMulVec_self_star _, ?_⟩⟩
  unfold pureState
  rw [Matrix.trace]
  simp only [Matrix.diag, vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_eq_single g]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

lemma lamG_unitary {Γ : Type*} [Group Γ] [DecidableEq Γ] [Fintype Γ] (g : Γ) :
    lamG g ∈ Matrix.unitaryGroup Γ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hct : (lamG g)ᴴ = lamG g⁻¹ := by
    ext x y
    simp only [lamG, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : y = g * x
    · rw [if_pos h, if_pos (by rw [h]; simp)]; simp
    · rw [if_neg h, if_neg (by intro e; apply h; rw [e]; simp)]; simp
  rw [hct]
  ext x y
  simp only [lamG, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (g⁻¹ * y)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma card_G (k m : ℕ) [NeZero k] (n : ℕ) (hn : 1 ≤ n) (h : modulus k m = 2 ^ n) :
    Fintype.card (SLmod k m) = 3 * 2 ^ (3 * n - 2) := by
  have key : ∀ (N : ℕ) [NeZero N], N = 2 ^ n → Fintype.card (SL(2, ZMod N)) = 3 * 2 ^ (3 * n - 2) := by
    intro N _ hN
    subst hN
    exact CSL.card_SL n hn
  exact key (modulus k m) h

lemma modulus_pow (m : ℕ) : modulus k11 m = 2 ^ (272 * m) := by
  unfold modulus
  have e : 68 * (4 * m) = 272 * m := by ring
  rw [show 16 * k11 ^ 2 = 2 ^ 68 by unfold k11; norm_num, ← pow_mul, e]

lemma exp11 : 3 * (272 * m11) - 2 = 5268390106224805281791998 := by
  unfold m11 r11 k11; norm_num

lemma m11_pos : 1 ≤ m11 := by unfold m11 r11 k11; norm_num

lemma hk11 : ∃ s : ℕ, 1 ≤ s ∧ k11 = 2 ^ s := ⟨32, by norm_num, rfl⟩

lemma heta11 : Real.sqrt ((k11 * (k11 - 1) : ℕ) : ℝ) < (eta11 : ℝ) := by
  rw [Real.sqrt_lt' (by unfold eta11 k11; norm_num)]
  unfold eta11 k11; norm_num

lemma hL11 : (3 : ℝ) < L11 := by unfold L11; norm_num

end T11

namespace T11

open ConstructiveMOE

lemma r11_ge : 8 ≤ r11 := by unfold r11 k11; norm_num

lemma k11_cast : (k11 : ℝ) = 2 ^ 32 := by unfold k11; norm_num

lemma eta11_cast : (eta11 : ℝ) = 64 * 2 ^ 32 := by unfold eta11 k11; norm_num

lemma X_le : (2 * (eta11 : ℝ) + 1) * (3 / L11) ^ 700 ≤ 1 / 4 := by
  rw [eta11_cast]
  have h1 : ((24 : ℝ) / 25) ^ 100 ≤ 17 / 1000 := by norm_num
  have h2 : ((24 : ℝ) / 25) ^ 700 ≤ (17 / 1000) ^ 7 := by
    rw [show (700 : ℕ) = 100 * 7 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h1 7
  have h3 : (3 : ℝ) / L11 = 24 / 25 := by unfold L11; norm_num
  rw [h3]
  have h4 : (0 : ℝ) ≤ 2 * (64 * 2 ^ 32) + 1 := by positivity
  calc ((2 : ℝ) * (64 * 2 ^ 32) + 1) * (24 / 25) ^ 700 ≤ ((2 : ℝ) * (64 * 2 ^ 32) + 1) * (17 / 1000) ^ 7 :=
        mul_le_mul_of_nonneg_left h2 h4
    _ ≤ 1 / 4 := by norm_num

lemma delta_le : 2 * (2 * (eta11 : ℝ) + 1) ^ (k11 * (k11 - 1)) * (3 / L11) ^ (2 * m11) ≤ 1 / 32768 := by
  have hr : k11 * (k11 - 1) = r11 := rfl
  have hm : 2 * m11 = 700 * r11 := by unfold m11; ring
  rw [hr, hm, pow_mul, mul_assoc, ← mul_pow]
  set X := (2 * (eta11 : ℝ) + 1) * (3 / L11) ^ 700 with hX
  have hX0 : 0 ≤ X := by
    rw [hX]; have : (0 : ℝ) < L11 := by unfold L11; norm_num
    positivity
  have hX1 : X ≤ 1 / 4 := X_le
  have h8 : X ^ r11 ≤ X ^ 8 := pow_le_pow_of_le_one hX0 (by linarith) r11_ge
  have h9 : X ^ 8 ≤ (1 / 4) ^ 8 := pow_le_pow_left₀ hX0 hX1 8
  have : (1 / 4 : ℝ) ^ 8 = 1 / 65536 := by norm_num
  linarith

lemma eps_lt : Real.sqrt ((k11 * (k11 - 1) : ℕ) : ℝ) / eta11 < 1 / 64 := by
  have hk : (0 : ℝ) < k11 := by rw [k11_cast]; positivity
  have hs : Real.sqrt ((k11 * (k11 - 1) : ℕ) : ℝ) < k11 := by
    rw [Real.sqrt_lt' hk]
    have h1 : ((k11 * (k11 - 1) : ℕ) : ℝ) = (k11 : ℝ) * ((k11 : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by unfold k11; norm_num)]; push_cast; ring
    rw [h1]; nlinarith
  rw [div_lt_iff₀ (by rw [eta11_cast]; positivity), eta11_cast, ← k11_cast]
  linarith

end T11

open ConstructiveMOE T11 in
/-- **Theorem 1.1**, Shou–Gorshkov, arXiv:2609.23946v2, p. 2. -/
theorem solution :
    Fintype.card G11 = 3 * 2 ^ 5268390106224805281791998 ∧
    (∀ j, U11 j ∈ Matrix.unitaryGroup G11 ℂ) ∧ F11.IsHermitian ∧
    2 * Hmin Phi11 - Hmin (tensorMap Phi11 Phi11) > 3 / 17179869184 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := card_G k11 m11 (272 * m11) (by have := m11_pos; omega) (modulus_pow m11)
    rw [exp11] at h
    exact h
  · intro j; exact lamG_unitary _
  · exact (ConstructiveMOE.lemma_3_2 k11 m11 eta11 L11 hk11 m11_pos heta11 hL11).2.1.1.isHermitian
  · set ε := Real.sqrt ((k11 * (k11 - 1) : ℕ) : ℝ) / eta11 with hεdef
    have hε64 : ε < 1 / 64 := eps_lt
    have hε0 : 0 ≤ ε := by positivity
    have hε1 : ε < 1 := by linarith
    have hnet : IsEpsNet (Fin k11) eta11 ε := NET.isEpsNet eta11 heta11
    haveI := density_nonempty (n := G11)
    haveI := density_nonempty (n := G11 × G11)
    have hk : (k11 : ℝ) = 2 ^ 32 := k11_cast
    have hkpos : (0 : ℝ) < k11 := by rw [hk]; positivity
    -- one copy
    set a := Real.log k11 - L11 ^ 2 / (k11 * (1 - ε) ^ 2) with ha
    have H1 : a ≤ Hmin Phi11 := by
      apply le_ciInf
      intro ρ
      exact proposition_4_2 k11 m11 eta11 L11 hk11 m11_pos heta11 hL11 ε hε1 hnet ρ.1 ρ.2
    -- two copies
    obtain ⟨_, _, ⟨_, hτ⟩, _⟩ := ConstructiveMOE.lemma_3_2 k11 m11 eta11 L11 hk11 m11_pos heta11 hL11
    set τ := (ntr (Fdamp k11 m11 eta11 L11 * Fdamp k11 m11 eta11 L11)).re with hτdef
    have hδ := delta_le
    set t : ℝ := 1 / 32768 with ht
    have hτt : 1 - t ≤ τ := (sub_le_sub_left hδ 1).trans hτ
    set c1 := (1 - t) ^ 2 with hc1
    have hc1τ : c1 ≤ τ ^ 2 := by
      rw [hc1]; exact pow_le_pow_left₀ (by rw [ht]; norm_num) hτt 2
    have hc1k : 1 / (k11 : ℝ) ≤ c1 := by rw [hk, hc1, ht]; norm_num
    have hc1le : c1 ≤ 1 := by rw [hc1, ht]; norm_num
    have H2v := (proposition_4_3 k11 m11 eta11 L11 hk11 m11_pos heta11 hL11).2 c1 hc1τ hc1k hc1le
    set b := 2 * Real.log k11 - (c1 * Real.log k11 - 1) / k11 with hb
    have H2 : Hmin (tensorMap Phi11 Phi11) ≤ max b 0 := by
      by_cases hbdd : BddBelow (Set.range fun ρ : {ρ : Matrix (G11 × G11) (G11 × G11) ℂ // IsDensity ρ} =>
          vonNeumann (tensorMap Phi11 Phi11 ρ.1))
      · have := ciInf_le hbdd ⟨pureState (bellVec (SLmod k11 m11)), bell_density⟩
        exact (this.trans H2v).trans (le_max_left _ _)
      · have h0 : Hmin (tensorMap Phi11 Phi11) = 0 := Real.iInf_of_not_bddBelow hbdd
        rw [h0]; exact le_max_right _ _
    -- numerics
    have hlog : Real.log k11 = 32 * Real.log 2 := by rw [hk, Real.log_pow]; norm_num
    have hlog2 := Real.log_two_gt_d9
    have hL : L11 ^ 2 = 625 / 64 := by unfold L11; norm_num
    have h1e : (63 / 64 : ℝ) ^ 2 < (1 - ε) ^ 2 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have hq : L11 ^ 2 / (1 - ε) ^ 2 < 40000 / 3969 := by
      rw [hL, div_lt_iff₀ (by positivity)]
      nlinarith
    have hapos : 1 < a := by
      rw [ha, hlog]
      have : L11 ^ 2 / (k11 * (1 - ε) ^ 2) = L11 ^ 2 / (1 - ε) ^ 2 / k11 := by
        field_simp
      rw [this, hk]
      have : L11 ^ 2 / (1 - ε) ^ 2 / 2 ^ 32 < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      linarith
    have hgap : 3 / 17179869184 < 2 * a - b := by
      rw [ha, hb, hlog]
      have e1 : L11 ^ 2 / (k11 * (1 - ε) ^ 2) = L11 ^ 2 / (1 - ε) ^ 2 / k11 := by field_simp
      rw [e1, hk]
      have hc1v : (1 - 1 / 32768 : ℝ) ^ 2 * (32 * 0.6931471803) - 1 - 2 * (40000 / 3969) > 3 / 4 := by norm_num
      have hc1lb : (1 - 1 / 32768 : ℝ) ^ 2 * (32 * 0.6931471803) ≤ c1 * (32 * Real.log 2) := by
        rw [hc1, ht]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith
      rw [show (2 : ℝ) * (32 * Real.log 2 - L11 ^ 2 / (1 - ε) ^ 2 / 2 ^ 32) -
          (2 * (32 * Real.log 2) - (c1 * (32 * Real.log 2) - 1) / 2 ^ 32) =
          (c1 * (32 * Real.log 2) - 1 - 2 * (L11 ^ 2 / (1 - ε) ^ 2)) / 2 ^ 32 by ring]
      rw [show (3 : ℝ) / 17179869184 = (3 / 4) / 2 ^ 32 by norm_num]
      apply div_lt_div_of_pos_right _ (by positivity)
      linarith
    have : 2 * Hmin Phi11 - Hmin (tensorMap Phi11 Phi11) ≥ 2 * a - max b 0 := by linarith
    rcases le_total b 0 with hb0 | hb0
    · rw [max_eq_right hb0] at this
      have : (3 : ℝ) / 17179869184 < 2 * a := by
        have : (3 : ℝ) / 17179869184 < 1 := by norm_num
        linarith
      linarith
    · rw [max_eq_left hb0] at this
      linarith
