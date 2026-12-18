-- Prove2me | solution 1 for StreamDQI.claim_4_2
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:01:14.028176+00:00
-- url     : https://prove2.me/submissions/0345ef3c-5d10-434a-888a-496442273632

import Mathlib
import Definitions.hex_01.hex_ae.Def_StreamDQI_DQIState
import Theorems.hex_7e.hex_74.Thm_StreamDQI_claim_4_1
import Theorems.hex_3c.hex_3f.Thm_StreamDQI_claim_5_1

set_option autoImplicit false

open StreamDQI

section Helpers

lemma omegaPow_zero (q : ℕ) : omegaPow q 0 = 1 := by
  simp [omegaPow]

lemma omegaPow_add {q : ℕ} [Fact q.Prime] (x y : ZMod q) :
    omegaPow q (x + y) = omegaPow q x * omegaPow q y := by
  have hq : (q : ℕ) ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  simp only [omegaPow, ← Complex.exp_add]
  rw [Complex.exp_eq_exp_iff_exists_int]
  have hmod : ((x + y).val : ℤ) ≡ (x.val : ℤ) + (y.val : ℤ) [ZMOD q] := by
    rw [ZMod.val_add]
    exact_mod_cast (Nat.mod_modEq (x.val + y.val) q)
  obtain ⟨k, hk⟩ := hmod.symm.dvd
  refine ⟨k, ?_⟩
  have hkC : ((x + y).val : ℂ) = (x.val : ℂ) + (y.val : ℂ) + (q : ℂ) * (k : ℤ) := by
    have h1 : ((x + y).val : ℤ) = (x.val : ℤ) + (y.val : ℤ) + (q : ℤ) * k := by linarith
    exact_mod_cast h1
  calc 2 * ↑Real.pi * Complex.I * ↑(x + y).val / ↑q
      = 2 * ↑Real.pi * Complex.I * (↑x.val + ↑y.val + ↑q * ↑k) / ↑q := by rw [hkC]
    _ = (2 * ↑Real.pi * Complex.I * ↑x.val / ↑q + 2 * ↑Real.pi * Complex.I * ↑y.val / ↑q) +
          ↑k * (2 * ↑Real.pi * Complex.I) := by
          field_simp [hqC]

lemma omegaPow_neg {q : ℕ} [Fact q.Prime] (x : ZMod q) :
    omegaPow q (-x) = star (omegaPow q x) := by
  have hmul : omegaPow q (-x) * omegaPow q x = 1 := by
    rw [← omegaPow_add, neg_add_cancel, omegaPow_zero]
  have hnorm : ‖omegaPow q x‖ = 1 := by
    simp only [omegaPow]
    have : 2 * ↑Real.pi * Complex.I * ↑x.val / ↑q =
        ((2 * Real.pi * (x.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hstar : star (omegaPow q x) * omegaPow q x = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hne : omegaPow q x ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

lemma omegaPow_sum {ι : Type*} [Fintype ι] {q : ℕ} [Fact q.Prime] (f : ι → ZMod q) :
    omegaPow q (∑ i, f i) = ∏ i, omegaPow q (f i) := by
  classical
  refine Finset.induction_on (Finset.univ : Finset ι) (by simp [omegaPow_zero]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.prod_insert ha, omegaPow_add, ih]

lemma sum_omegaPow_zmod {q : ℕ} [Fact q.Prime] (d : ZMod q) :
    ∑ u : ZMod q, omegaPow q (u * d) = if d = 0 then (q : ℂ) else 0 := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  split_ifs with hd
  · subst hd
    simp [omegaPow_zero]
  · have hnz : NeZero q := ⟨hq.ne'⟩
    have hpow : ∀ n : ℕ, omegaPow q ((n : ZMod q) * d) = (omegaPow q d) ^ n := by
      intro n
      induction n with
      | zero => simp [omegaPow_zero]
      | succ n ih =>
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, omegaPow_add, ih, pow_succ]
    let e : ZMod q ≃ Fin q :=
      { toFun := fun u => ⟨u.val, ZMod.val_lt u⟩
        invFun := fun i => (i : ZMod q)
        left_inv := fun u => ZMod.natCast_zmod_val u
        right_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
    have hsum : ∑ u : ZMod q, omegaPow q (u * d) = ∑ i : Fin q, (omegaPow q d) ^ (i : ℕ) := by
      refine Fintype.sum_equiv e _ _ (fun u => ?_)
      simp only [e, Equiv.coe_fn_mk]
      rw [← hpow u.val, ZMod.natCast_zmod_val]
    rw [hsum]
    have hw1 : omegaPow q d ≠ 1 := by
      intro h
      rw [omegaPow, Complex.exp_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
      have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hk1 : 2 * ↑Real.pi * Complex.I * ↑d.val = ↑k * (2 * ↑Real.pi * Complex.I) * ↑q := by
        have := congrArg (· * (q : ℂ)) hk
        simp only [div_mul_cancel₀ _ hqC] at this
        exact this
      have h2 : (d.val : ℂ) = (k : ℂ) * (q : ℂ) :=
        mul_left_cancel₀ hpi (by linear_combination hk1)
      have h3 : (d.val : ℤ) = k * (q : ℤ) := by exact_mod_cast h2
      have hlt : (d.val : ℤ) < q := Int.ofNat_lt.mpr (ZMod.val_lt d)
      have hge : 0 ≤ (d.val : ℤ) := Int.natCast_nonneg _
      have hqpos : (0 : ℤ) < q := Int.natCast_pos.mpr hq
      have hk0 : k = 0 := by nlinarith
      subst hk0
      have hd0 : d.val = 0 := by omega
      have : d = 0 := by rw [← ZMod.natCast_zmod_val d, hd0, Nat.cast_zero]
      exact hd this
    have hwq : (omegaPow q d) ^ q = 1 := by
      rw [← hpow q, ZMod.natCast_self, zero_mul, omegaPow_zero]
    have hgeom : (omegaPow q d - 1) * ∑ i : Fin q, (omegaPow q d) ^ (i : ℕ) =
        (omegaPow q d) ^ q - 1 := by
      rw [Fin.sum_univ_eq_sum_range, mul_comm, geom_sum_mul]
    rw [hwq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw1)

lemma sum_omegaPow_fun {q m : ℕ} [Fact q.Prime] (d : Fin m → ZMod q) :
    ∑ u : Fin m → ZMod q, omegaPow q (∑ r : Fin m, u r * d r) =
      if d = 0 then ((q : ℂ) ^ m) else 0 := by
  have h1 : (∑ u : Fin m → ZMod q, omegaPow q (∑ r : Fin m, u r * d r)) =
      ∏ r : Fin m, ∑ a : ZMod q, omegaPow q (a * d r) := by
    simp_rw [omegaPow_sum]
    exact (Fintype.prod_sum (fun r a => omegaPow q (a * d r))).symm
  rw [h1]
  simp_rw [sum_omegaPow_zmod]
  split_ifs with hd
  · subst hd
    simp
  · have hne : ∃ r, d r ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (funext h)
    obtain ⟨r, hr⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

lemma sum_omegaPow_dotSym {q ℓ : ℕ} [Fact q.Prime] (d : Sym q ℓ) :
    ∑ w : Sym q ℓ, omegaPow q (dotSym w d) = if d = 0 then ((q : ℂ) ^ ℓ) else 0 := by
  simpa [dotSym] using sum_omegaPow_fun (q := q) (m := ℓ) d

lemma dotSym_comm {q ℓ : ℕ} (x y : Sym q ℓ) : dotSym x y = dotSym y x := by
  simp only [dotSym]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma dotSym_sub_left {q ℓ : ℕ} (x y z : Sym q ℓ) :
    dotSym (x - y) z = dotSym x z - dotSym y z := by
  simp only [dotSym, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dotSym_sub_right {q ℓ : ℕ} (x y z : Sym q ℓ) :
    dotSym x (y - z) = dotSym x y - dotSym x z := by
  simp only [dotSym, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma fourier_inversion {q ℓ : ℕ} [Fact q.Prime] (f : Sym q ℓ → ℂ) (a : Sym q ℓ) :
    (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z : Sym q ℓ, f z * ∑ w : Sym q ℓ, omegaPow q (dotSym (a - z) w) = f a := by
  have hqpow : ((q : ℂ) ^ ℓ) ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
  have hswap : ∀ z, ∑ w : Sym q ℓ, omegaPow q (dotSym (a - z) w) =
      ∑ w : Sym q ℓ, omegaPow q (dotSym w (a - z)) := fun z =>
    Finset.sum_congr rfl fun w _ => congrArg (omegaPow q) (dotSym_comm _ _)
  simp_rw [hswap, sum_omegaPow_dotSym]
  have hsing : ∑ z : Sym q ℓ, f z * (if a - z = 0 then ((q : ℂ) ^ ℓ) else 0) =
      f a * ((q : ℂ) ^ ℓ) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      have hne : a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
      simp [hne]
    · simp
  rw [hsing]
  push_cast
  rw [mul_left_comm, inv_mul_cancel₀ hqpow, mul_one]

/-! ### Codeword - GH duality and blockWt -/

def deltaVec {q ℓ : ℕ} (i : Fin (q - 1)) (w : Sym q ℓ) : Fin (q - 1) → Sym q ℓ :=
  fun j => if j = i then w else 0

lemma GH_add {q ℓ n K : ℕ} (a : Fin n → ZMod q) (e₁ e₂ : Fin n → Sym q ℓ) :
    GH K a (e₁ + e₂) = GH K a e₁ + GH K a e₂ := by
  ext r
  simp only [GH, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma GH_neg {q ℓ n K : ℕ} (a : Fin n → ZMod q) (e : Fin n → Sym q ℓ) :
    GH K a (-e) = -GH K a e := by
  ext r
  simp only [GH, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

lemma GH_sub {q ℓ n K : ℕ} (a : Fin n → ZMod q) (e₁ e₂ : Fin n → Sym q ℓ) :
    GH K a (e₁ - e₂) = GH K a e₁ - GH K a e₂ := by
  rw [sub_eq_add_neg, GH_add, GH_neg, sub_eq_add_neg]

lemma GH_deltaVec {q ℓ : ℕ} (u : Fin (Kdim q ℓ) → ZMod q) (i : Fin (q - 1)) (w : Sym q ℓ) :
    ∑ r : Fin (Kdim q ℓ), u r * GH (Kdim q ℓ) (evalPt q) (deltaVec i w) r =
      dotSym (codeword (evalPt q) u i) w := by
  classical
  simp only [GH, deltaVec, dotSym, codeword, jet, polyOf]
  have h1 : ∀ r : Fin (Kdim q ℓ),
      (∑ k : Fin (q - 1), ∑ j : Fin ℓ,
        (Polynomial.hasseDeriv (j : ℕ) (Polynomial.X ^ (r : ℕ) : Polynomial (ZMod q))).eval (evalPt q k) *
          (if k = i then w else 0) j) =
      ∑ j : Fin ℓ,
        (Polynomial.hasseDeriv (j : ℕ) (Polynomial.X ^ (r : ℕ) : Polynomial (ZMod q))).eval (evalPt q i) * w j := by
    intro r
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  simp only [Polynomial.eval_finsetSum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hlin : Polynomial.hasseDeriv (j : ℕ) (Polynomial.C (u r) * Polynomial.X ^ (r : ℕ)) =
      Polynomial.C (u r) * Polynomial.hasseDeriv (j : ℕ) (Polynomial.X ^ (r : ℕ)) := by
    rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul]
  rw [hlin, Polynomial.eval_mul, Polynomial.eval_C]
  ring

lemma blockWt_triangle {q ℓ n : ℕ} (x y : Fin n → Sym q ℓ) :
    blockWt (x + y) ≤ blockWt x + blockWt y := by
  classical
  simp only [blockWt]
  have hsub : Finset.univ.filter (fun i => (x + y) i ≠ 0) ⊆
      Finset.univ.filter (fun i => x i ≠ 0) ∪ Finset.univ.filter (fun i => y i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Finset.mem_union] at hi ⊢
    by_contra h
    push Not at h
    exact hi (by rw [h.1, h.2, add_zero])
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

lemma blockWt_neg {q ℓ n : ℕ} (x : Fin n → Sym q ℓ) : blockWt (-x) = blockWt x := by
  classical
  simp only [blockWt, Pi.neg_apply, neg_ne_zero]

lemma blockWt_sub {q ℓ n : ℕ} (x y : Fin n → Sym q ℓ) :
    blockWt (x - y) ≤ blockWt x + blockWt y := by
  rw [sub_eq_add_neg]
  exact (blockWt_triangle x (-y)).trans (by rw [blockWt_neg])

lemma blockWt_deltaVec_le {q ℓ : ℕ} (i : Fin (q - 1)) (w : Sym q ℓ) :
    blockWt (deltaVec i w) ≤ 1 := by
  classical
  simp only [blockWt, deltaVec]
  have hsub : Finset.univ.filter (fun j : Fin (q - 1) => (if j = i then w else 0) ≠ 0) ⊆ {i} := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hj ⊢
    by_contra hne
    exact hj (if_neg hne)
  exact (Finset.card_le_card hsub).trans (by simp)

/-! ### Single-site operator and Vmap pull-back -/

noncomputable def blockMat (q ℓ : ℕ) [Fact q.Prime] (f : Sym q ℓ → ℂ) (a b : Sym q ℓ) : ℂ :=
  (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z : Sym q ℓ, omegaPow q (-(dotSym z (a - b))) * f z

noncomputable def opBlock {q ℓ : ℕ} [Fact q.Prime] (i : Fin (q - 1)) (f : Sym q ℓ → ℂ)
    (ψ : (Fin (q - 1) → Sym q ℓ) → ℂ) : (Fin (q - 1) → Sym q ℓ) → ℂ :=
  fun e => ∑ v : Sym q ℓ, blockMat q ℓ f (e i) v * ψ (Function.update e i v)

lemma opBlock_one {q ℓ : ℕ} [Fact q.Prime] (i : Fin (q - 1))
    (ψ : (Fin (q - 1) → Sym q ℓ) → ℂ) :
    opBlock i (fun _ => 1) ψ = ψ := by
  ext e
  simp only [opBlock, blockMat, mul_one]
  have hswap : ∀ v, ∑ z : Sym q ℓ, omegaPow q (-(dotSym z (e i - v))) =
      if e i - v = 0 then ((q : ℂ) ^ ℓ) else 0 := by
    intro v
    have h1 : (∑ z : Sym q ℓ, omegaPow q (-(dotSym z (e i - v)))) =
        ∑ z : Sym q ℓ, omegaPow q (dotSym z (-(e i - v))) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      simp only [dotSym, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [h1, sum_omegaPow_dotSym]
    simp only [neg_eq_zero]
  simp_rw [hswap]
  have hqpow : ((q : ℂ) ^ ℓ) ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero)
  rw [Finset.sum_eq_single (e i)]
  · simp only [sub_self, ↓reduceIte, Function.update_eq_self]
    push_cast
    rw [inv_mul_cancel₀ hqpow, one_mul]
  · intro v _ hv
    have hne : e i - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
    simp [hne]
  · simp

lemma opBlock_add {q ℓ : ℕ} [Fact q.Prime] (i : Fin (q - 1)) (f : Sym q ℓ → ℂ)
    (ψ₁ ψ₂ : (Fin (q - 1) → Sym q ℓ) → ℂ) :
    opBlock i f (ψ₁ + ψ₂) = opBlock i f ψ₁ + opBlock i f ψ₂ := by
  ext e
  simp only [opBlock, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma opBlock_smul {q ℓ : ℕ} [Fact q.Prime] (i : Fin (q - 1)) (f : Sym q ℓ → ℂ) (c : ℂ)
    (ψ : (Fin (q - 1) → Sym q ℓ) → ℂ) :
    opBlock i f (c • ψ) = c • opBlock i f ψ := by
  ext e
  simp only [opBlock, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => by ring

lemma opBlock_sub {q ℓ : ℕ} [Fact q.Prime] (i : Fin (q - 1)) (f : Sym q ℓ → ℂ)
    (ψ₁ ψ₂ : (Fin (q - 1) → Sym q ℓ) → ℂ) :
    opBlock i f (ψ₁ - ψ₂) = opBlock i f ψ₁ - opBlock i f ψ₂ := by
  ext e
  simp only [opBlock, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma sum_subLeft_eq {α β : Type} [AddCommGroup α] [Fintype α] [AddCommMonoid β]
    (a : α) (f : α → β) : (∑ v : α, f v) = ∑ w : α, f (a - w) :=
  (Fintype.sum_equiv (Equiv.subLeft a) (fun w => f (a - w)) f fun _ => rfl).symm

lemma Vmap_twoBody_general {q ℓ : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hℓ : 1 ≤ ℓ)
    (ψ : (Fin (q - 1) → Sym q ℓ) → ℂ)
    (hsupp : ∀ e, e ∉ ball (ℓ := ℓ) (dUnique q) → ψ e = 0)
    (f₁ f₂ : Sym q ℓ → ℂ) (i j : Fin (q - 1)) :
    ∑ u : Fin (Kdim q ℓ) → ZMod q,
      f₁ (codeword (evalPt q) u i) * f₂ (codeword (evalPt q) u j) *
        (star (Vmap ψ u) * Vmap ψ u) =
      ∑ e : Fin (q - 1) → Sym q ℓ,
        star (ψ e) * opBlock i f₁ (opBlock j f₂ ψ) e := by
  have hq3 : 3 ≤ q := by omega
  have hq0 : (q : ℕ) ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hcK : ((q : ℂ) ^ Kdim q ℓ) ≠ 0 := pow_ne_zero (Kdim q ℓ) (Nat.cast_ne_zero.mpr hq0)
  have hsqrtK : (((Real.sqrt ((q : ℝ) ^ Kdim q ℓ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((q : ℝ) ^ Kdim q ℓ))⁻¹ : ℝ) : ℂ) = (((q : ℝ) ^ Kdim q ℓ)⁻¹ : ℂ) := by
    have hnonneg : 0 ≤ (q : ℝ) ^ Kdim q ℓ := by positivity
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hnonneg]
    push_cast; rfl
  have hLHS : ∀ u : Fin (Kdim q ℓ) → ZMod q,
      f₁ (codeword (evalPt q) u i) * f₂ (codeword (evalPt q) u j) *
        (star (Vmap ψ u) * Vmap ψ u) =
      (((q : ℝ) ^ ℓ)⁻¹ : ℂ) ^ 2 * (((q : ℝ) ^ Kdim q ℓ)⁻¹ : ℂ) *
        ∑ e₁ : Fin (q - 1) → Sym q ℓ, ∑ e₂ : Fin (q - 1) → Sym q ℓ,
          ∑ z₁ : Sym q ℓ, ∑ w₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ, ∑ w₂ : Sym q ℓ,
            star (ψ e₁) * ψ e₂ * f₁ z₁ * f₂ z₂ *
              omegaPow q (-(dotSym z₁ w₁) - dotSym z₂ w₂) *
              omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (e₂ - e₁ + deltaVec i w₁ + deltaVec j w₂) r) := by
    intro u
    have hstarV : star (Vmap ψ u) * Vmap ψ u =
        (((q : ℝ) ^ Kdim q ℓ)⁻¹ : ℂ) *
          ∑ e₁, ∑ e₂, star (ψ e₁) * ψ e₂ *
            omegaPow q (∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r)) := by
      have hst : star (Vmap ψ u) = (((Real.sqrt ((q : ℝ) ^ Kdim q ℓ))⁻¹ : ℝ) : ℂ) *
          ∑ e₁, star (ψ e₁) * omegaPow q (-(∑ r, u r * GH (Kdim q ℓ) (evalPt q) e₁ r)) := by
        simp only [Vmap, star_mul, star_sum, Complex.star_def, Complex.conj_ofReal, mul_comm]
        congr 1
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [← Complex.star_def, ← omegaPow_neg, mul_comm]
      have hV : Vmap ψ u = (((Real.sqrt ((q : ℝ) ^ Kdim q ℓ))⁻¹ : ℝ) : ℂ) *
          ∑ e₂, ψ e₂ * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) e₂ r) := by
        simp only [Vmap]
        congr 1
        refine Finset.sum_congr rfl fun e₂ _ => mul_comm _ _
      rw [hst, hV]
      calc ((((Real.sqrt ((q : ℝ) ^ Kdim q ℓ))⁻¹ : ℝ) : ℂ) *
              ∑ e₁, star (ψ e₁) * omegaPow q (-(∑ r, u r * GH (Kdim q ℓ) (evalPt q) e₁ r))) *
            ((((Real.sqrt ((q : ℝ) ^ Kdim q ℓ))⁻¹ : ℝ) : ℂ) *
              ∑ e₂, ψ e₂ * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) e₂ r))
          = (((q : ℝ) ^ Kdim q ℓ)⁻¹ : ℂ) *
              ((∑ e₁, star (ψ e₁) * omegaPow q (-(∑ r, u r * GH (Kdim q ℓ) (evalPt q) e₁ r))) *
                (∑ e₂, ψ e₂ * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) e₂ r))) := by
              rw [← hsqrtK]; ring
        _ = (((q : ℝ) ^ Kdim q ℓ)⁻¹ : ℂ) * ∑ e₁, ∑ e₂,
              star (ψ e₁) * ψ e₂ *
                omegaPow q (∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r)) := by
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun e₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e₂ _ => ?_
              have hsub : ∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r) =
                  (∑ r, u r * GH (Kdim q ℓ) (evalPt q) e₂ r) + -(∑ r, u r * GH (Kdim q ℓ) (evalPt q) e₁ r) := by
                simp only [sub_eq_add_neg, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
              rw [hsub, omegaPow_add]; ring
    have hf1 : f₁ (codeword (evalPt q) u i) =
        (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z₁, ∑ w₁, f₁ z₁ * omegaPow q (-(dotSym z₁ w₁)) *
          omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec i w₁) r) := by
      conv_lhs => rw [← fourier_inversion f₁ (codeword (evalPt q) u i)]
      congr 1
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [dotSym_sub_left, sub_eq_add_neg, omegaPow_add, GH_deltaVec]
      ring
    have hf2 : f₂ (codeword (evalPt q) u j) =
        (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z₂, ∑ w₂, f₂ z₂ * omegaPow q (-(dotSym z₂ w₂)) *
          omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec j w₂) r) := by
      conv_lhs => rw [← fourier_inversion f₂ (codeword (evalPt q) u j)]
      congr 1
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [dotSym_sub_left, sub_eq_add_neg, omegaPow_add, GH_deltaVec]
      ring
    rw [hf1, hf2, hstarV]
    set cL : ℂ := (((q : ℝ) ^ ℓ)⁻¹ : ℂ)
    set cK : ℂ := (((q : ℝ) ^ Kdim q ℓ)⁻¹ : ℂ)
    have hmul :
        (cL * ∑ z₁, ∑ w₁, f₁ z₁ * omegaPow q (-(dotSym z₁ w₁)) *
            omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec i w₁) r)) *
          (cL * ∑ z₂, ∑ w₂, f₂ z₂ * omegaPow q (-(dotSym z₂ w₂)) *
            omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec j w₂) r)) *
          (cK * ∑ e₁, ∑ e₂, star (ψ e₁) * ψ e₂ *
            omegaPow q (∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r))) =
        cL ^ 2 * cK *
          ((∑ e₁, ∑ e₂, star (ψ e₁) * ψ e₂ *
              omegaPow q (∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r))) *
           (∑ z₁, ∑ w₁, f₁ z₁ * omegaPow q (-(dotSym z₁ w₁)) *
              omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec i w₁) r)) *
           (∑ z₂, ∑ w₂, f₂ z₂ * omegaPow q (-(dotSym z₂ w₂)) *
              omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec j w₂) r))) := by ring
    rw [hmul]
    congr 1
    have hprod2 : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
        (A : α → ℂ) (B : β → ℂ) (C : γ → ℂ),
        (∑ a, A a) * (∑ b, B b) * (∑ c, C c) = ∑ a, ∑ b, ∑ c, A a * B b * C c := by
      intro α β γ _ _ _ A B C
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      calc (A a * ∑ b, B b) * ∑ c, C c
          = (∑ b, A a * B b) * ∑ c, C c := by
              congr 1
              exact Finset.mul_sum _ _ _
        _ = ∑ b, (A a * B b) * ∑ c, C c := by rw [Finset.sum_mul]
        _ = ∑ b, ∑ c, A a * B b * C c := Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
    let fE₁ : (Fin (q - 1) → Sym q ℓ) → ℂ := fun e₁ =>
      ∑ e₂ : Fin (q - 1) → Sym q ℓ,
        star (ψ e₁) * ψ e₂ * omegaPow q (∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r))
    let fZ₁ : Sym q ℓ → ℂ := fun z₁ =>
      ∑ w₁ : Sym q ℓ, f₁ z₁ * omegaPow q (-dotSym z₁ w₁) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec i w₁) r)
    let fZ₂ : Sym q ℓ → ℂ := fun z₂ =>
      ∑ w₂ : Sym q ℓ, f₂ z₂ * omegaPow q (-dotSym z₂ w₂) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec j w₂) r)
    change (∑ e₁, fE₁ e₁) * (∑ z₁, fZ₁ z₁) * (∑ z₂, fZ₂ z₂) = _
    rw [hprod2 fE₁ fZ₁ fZ₂]
    have hreord :
        (∑ e₁ : Fin (q - 1) → Sym q ℓ, ∑ z₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ,
          (∑ e₂ : Fin (q - 1) → Sym q ℓ,
            star (ψ e₁) * ψ e₂ * omegaPow q (∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r))) *
          (∑ w₁ : Sym q ℓ, f₁ z₁ * omegaPow q (-dotSym z₁ w₁) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec i w₁) r)) *
          (∑ w₂ : Sym q ℓ, f₂ z₂ * omegaPow q (-dotSym z₂ w₂) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec j w₂) r))) =
        ∑ e₁ : Fin (q - 1) → Sym q ℓ, ∑ e₂ : Fin (q - 1) → Sym q ℓ,
          ∑ z₁ : Sym q ℓ, ∑ w₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ, ∑ w₂ : Sym q ℓ,
            (star (ψ e₁) * ψ e₂ * omegaPow q (∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r))) *
              (f₁ z₁ * omegaPow q (-dotSym z₁ w₁) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec i w₁) r)) *
              (f₂ z₂ * omegaPow q (-dotSym z₂ w₂) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec j w₂) r)) := by
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      have hs1 :
          (∑ z₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ,
            (∑ e₂ : Fin (q - 1) → Sym q ℓ, star (ψ e₁) * ψ e₂ * omegaPow q (∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r))) *
            (∑ w₁ : Sym q ℓ, f₁ z₁ * omegaPow q (-dotSym z₁ w₁) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec i w₁) r)) *
            (∑ w₂ : Sym q ℓ, f₂ z₂ * omegaPow q (-dotSym z₂ w₂) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec j w₂) r))) =
          ∑ z₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ, ∑ e₂ : Fin (q - 1) → Sym q ℓ, ∑ w₁ : Sym q ℓ, ∑ w₂ : Sym q ℓ,
            (star (ψ e₁) * ψ e₂ * omegaPow q (∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r))) *
              (f₁ z₁ * omegaPow q (-dotSym z₁ w₁) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec i w₁) r)) *
              (f₂ z₂ * omegaPow q (-dotSym z₂ w₂) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec j w₂) r)) := by
        refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
        exact hprod2 _ _ _
      rw [hs1]
      have hs2 :
          (∑ z₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ, ∑ e₂ : Fin (q - 1) → Sym q ℓ, ∑ w₁ : Sym q ℓ, ∑ w₂ : Sym q ℓ,
            (star (ψ e₁) * ψ e₂ * omegaPow q (∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r))) *
              (f₁ z₁ * omegaPow q (-dotSym z₁ w₁) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec i w₁) r)) *
              (f₂ z₂ * omegaPow q (-dotSym z₂ w₂) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec j w₂) r))) =
          ∑ z₁ : Sym q ℓ, ∑ e₂ : Fin (q - 1) → Sym q ℓ, ∑ z₂ : Sym q ℓ, ∑ w₁ : Sym q ℓ, ∑ w₂ : Sym q ℓ,
            (star (ψ e₁) * ψ e₂ * omegaPow q (∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r))) *
              (f₁ z₁ * omegaPow q (-dotSym z₁ w₁) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec i w₁) r)) *
              (f₂ z₂ * omegaPow q (-dotSym z₂ w₂) * omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec j w₂) r)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hs2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hreord]
    refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ =>
      Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun w₁ _ =>
      Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun w₂ _ => ?_
    have hGH : ∑ r, u r * GH (Kdim q ℓ) (evalPt q) (e₂ - e₁ + deltaVec i w₁ + deltaVec j w₂) r =
        (∑ r, u r * (GH (Kdim q ℓ) (evalPt q) e₂ r - GH (Kdim q ℓ) (evalPt q) e₁ r)) +
        (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec i w₁) r) +
        (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (deltaVec j w₂) r) := by
      simp only [GH_add, GH_sub, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub,
        Finset.sum_add_distrib]
    rw [hGH, omegaPow_add, omegaPow_add, sub_eq_add_neg, omegaPow_add]
    ring
  simp_rw [hLHS]
  rw [← Finset.mul_sum]
  have hswap :
      (∑ u : Fin (Kdim q ℓ) → ZMod q,
        ∑ e₁ : Fin (q - 1) → Sym q ℓ, ∑ e₂ : Fin (q - 1) → Sym q ℓ,
          ∑ z₁ : Sym q ℓ, ∑ w₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ, ∑ w₂ : Sym q ℓ,
            star (ψ e₁) * ψ e₂ * f₁ z₁ * f₂ z₂ *
              omegaPow q (-dotSym z₁ w₁ - dotSym z₂ w₂) *
              omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (e₂ - e₁ + deltaVec i w₁ + deltaVec j w₂) r)) =
      ∑ e₁ : Fin (q - 1) → Sym q ℓ, ∑ e₂ : Fin (q - 1) → Sym q ℓ,
        ∑ z₁ : Sym q ℓ, ∑ w₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ, ∑ w₂ : Sym q ℓ,
          ∑ u : Fin (Kdim q ℓ) → ZMod q,
            star (ψ e₁) * ψ e₂ * f₁ z₁ * f₂ z₂ *
              omegaPow q (-dotSym z₁ w₁ - dotSym z₂ w₂) *
              omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (e₂ - e₁ + deltaVec i w₁ + deltaVec j w₂) r) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    exact Finset.sum_comm
  rw [hswap]
  have hcollapse :
      (∑ e₁ : Fin (q - 1) → Sym q ℓ, ∑ e₂ : Fin (q - 1) → Sym q ℓ,
        ∑ z₁ : Sym q ℓ, ∑ w₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ, ∑ w₂ : Sym q ℓ,
          ∑ u : Fin (Kdim q ℓ) → ZMod q,
            star (ψ e₁) * ψ e₂ * f₁ z₁ * f₂ z₂ *
              omegaPow q (-dotSym z₁ w₁ - dotSym z₂ w₂) *
              omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (e₂ - e₁ + deltaVec i w₁ + deltaVec j w₂) r)) =
      ((q : ℂ) ^ Kdim q ℓ) *
        ∑ e₁, ∑ z₁, ∑ w₁, ∑ z₂, ∑ w₂,
          star (ψ e₁) * ψ (e₁ - deltaVec i w₁ - deltaVec j w₂) * f₁ z₁ * f₂ z₂ *
            omegaPow q (-dotSym z₁ w₁ - dotSym z₂ w₂) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    have he₁_swap :
        (∑ e₂ : Fin (q - 1) → Sym q ℓ, ∑ z₁ : Sym q ℓ, ∑ w₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ, ∑ w₂ : Sym q ℓ,
          ∑ u : Fin (Kdim q ℓ) → ZMod q,
            star (ψ e₁) * ψ e₂ * f₁ z₁ * f₂ z₂ *
              omegaPow q (-dotSym z₁ w₁ - dotSym z₂ w₂) *
              omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (e₂ - e₁ + deltaVec i w₁ + deltaVec j w₂) r)) =
        ∑ z₁ : Sym q ℓ, ∑ w₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ, ∑ w₂ : Sym q ℓ, ∑ e₂ : Fin (q - 1) → Sym q ℓ,
          (star (ψ e₁) * ψ e₂ * f₁ z₁ * f₂ z₂ * omegaPow q (-dotSym z₁ w₁ - dotSym z₂ w₂)) *
            (∑ u : Fin (Kdim q ℓ) → ZMod q,
              omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (e₂ - e₁ + deltaVec i w₁ + deltaVec j w₂) r)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      rw [Finset.mul_sum]
    rw [he₁_swap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    have hinner :
        (∑ e₂, (star (ψ e₁) * ψ e₂ * f₁ z₁ * f₂ z₂ * omegaPow q (-dotSym z₁ w₁ - dotSym z₂ w₂)) *
          (∑ u : Fin (Kdim q ℓ) → ZMod q,
            omegaPow q (∑ r, u r * GH (Kdim q ℓ) (evalPt q) (e₂ - e₁ + deltaVec i w₁ + deltaVec j w₂) r))) =
        ((q : ℂ) ^ Kdim q ℓ) *
          (star (ψ e₁) * ψ (e₁ - deltaVec i w₁ - deltaVec j w₂) * f₁ z₁ * f₂ z₂ *
            omegaPow q (-dotSym z₁ w₁ - dotSym z₂ w₂)) := by
      simp_rw [sum_omegaPow_fun]
      rw [Finset.sum_eq_single (e₁ - deltaVec i w₁ - deltaVec j w₂)]
      · have hzero : (e₁ - deltaVec i w₁ - deltaVec j w₂) - e₁ + deltaVec i w₁ + deltaVec j w₂ = 0 := by
          ext k j; simp; ring
        have hGH0 : GH (Kdim q ℓ) (evalPt q) (0 : Fin (q - 1) → Sym q ℓ) = 0 := by
          ext r; simp [GH]
        rw [hzero, hGH0, if_pos rfl]
        ring
      · intro e₂ _ hne
        by_cases hψ1 : ψ e₁ = 0
        · simp [hψ1]
        by_cases hψ2 : ψ e₂ = 0
        · simp [hψ2]
        have he1b : e₁ ∈ ball (ℓ := ℓ) (dUnique q) := by
          by_contra hc; exact hψ1 (hsupp e₁ hc)
        have he2b : e₂ ∈ ball (ℓ := ℓ) (dUnique q) := by
          by_contra hc; exact hψ2 (hsupp e₂ hc)
        have hw1 : (blockWt e₁ : ℤ) ≤ dUnique q := by
          simpa only [ball, Finset.mem_filter, Finset.mem_univ, true_and] using he1b
        have hw2 : (blockWt e₂ : ℤ) ≤ dUnique q := by
          simpa only [ball, Finset.mem_filter, Finset.mem_univ, true_and] using he2b
        set d : Fin (q - 1) → Sym q ℓ := e₂ - e₁ + deltaVec i w₁ + deltaVec j w₂
        have hdne : d ≠ 0 := by
          intro hd0
          apply hne
          ext k m
          have := congrFun (congrFun hd0 k) m
          simp only [d, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at this ⊢
          exact eq_of_sub_eq_zero (by linear_combination this)
        have hwt_d : blockWt d ≤ blockWt e₂ + blockWt e₁ + 1 + 1 := by
          have h1 := blockWt_triangle (e₂ - e₁ + deltaVec i w₁) (deltaVec j w₂)
          have h2 := blockWt_triangle (e₂ - e₁) (deltaVec i w₁)
          have h3 := blockWt_sub e₂ e₁
          have h4 := blockWt_deltaVec_le i w₁
          have h5 := blockWt_deltaVec_le j w₂
          change blockWt (e₂ - e₁ + deltaVec i w₁ + deltaVec j w₂) ≤ _
          omega
        have hd_bound : blockWt d < (q - 1) / 2 + 1 := by
          have hw1' : (blockWt e₁ : ℤ) ≤ ((q : ℤ) - 1) / 4 - 1 := hw1
          have hw2' : (blockWt e₂ : ℤ) ≤ ((q : ℤ) - 1) / 4 - 1 := hw2
          have hwt_dZ : (blockWt d : ℤ) ≤ (blockWt e₂ : ℤ) + (blockWt e₁ : ℤ) + 1 + 1 := by
            exact_mod_cast hwt_d
          have hdiv1 : (((q - 1) / 2 : ℕ) : ℤ) * 2 ≤ (q : ℤ) - 1 := by
            have := Nat.mul_div_le (q - 1) 2
            omega
          have hdiv2 : (q : ℤ) - 1 ≤ (((q - 1) / 2 : ℕ) : ℤ) * 2 + 1 := by omega
          have hltZ : (blockWt d : ℤ) < (((q - 1) / 2 : ℕ) : ℤ) + 1 := by omega
          exact_mod_cast hltZ
        have hGHne : GH (Kdim q ℓ) (evalPt q) d ≠ 0 := by
          intro hGH0
          have hGH0' : GH (Kdim q ℓ) (evalPt q) d =
              GH (Kdim q ℓ) (evalPt q) (0 : Fin (q - 1) → Sym q ℓ) := by
            rw [hGH0]; ext r; simp [GH]
          have hlb := claim_5_1 q ℓ hq3 hℓ d 0 hdne hGH0'
          have hsub0 : d - 0 = d := sub_zero d
          rw [hsub0] at hlb
          omega
        simp [hGHne]
      · simp
    exact hinner
  rw [hcollapse]
  have hcancel : (((q : ℝ) ^ ℓ)⁻¹ : ℂ) ^ 2 * (((q : ℝ) ^ Kdim q ℓ)⁻¹ : ℂ) * ((q : ℂ) ^ Kdim q ℓ) =
      (((q : ℝ) ^ ℓ)⁻¹ : ℂ) ^ 2 := by
    rw [mul_assoc]
    have hinv : (((q : ℝ) ^ Kdim q ℓ)⁻¹ : ℂ) * ((q : ℂ) ^ Kdim q ℓ) = 1 := by
      push_cast
      exact inv_mul_cancel₀ hcK
    rw [hinv, mul_one]
  rw [← mul_assoc, hcancel]
  -- Now match RHS
  have hRHS : ∀ e₁ : Fin (q - 1) → Sym q ℓ,
      star (ψ e₁) * opBlock i f₁ (opBlock j f₂ ψ) e₁ =
      (((q : ℝ) ^ ℓ)⁻¹ : ℂ) ^ 2 *
        ∑ z₁, ∑ w₁, ∑ z₂, ∑ w₂,
          star (ψ e₁) * ψ (e₁ - deltaVec i w₁ - deltaVec j w₂) * f₁ z₁ * f₂ z₂ *
            omegaPow q (-dotSym z₁ w₁ - dotSym z₂ w₂) := by
    intro e₁
    have hupdate : ∀ (e : Fin (q - 1) → Sym q ℓ) (k : Fin (q - 1)) (w : Sym q ℓ),
        Function.update e k (e k - w) = e - deltaVec k w := by
      intro e k w
      ext m
      by_cases hm : m = k
      · subst hm; simp [deltaVec]
      · simp [deltaVec, hm]
    have hop : opBlock i f₁ (opBlock j f₂ ψ) e₁ =
        (((q : ℝ) ^ ℓ)⁻¹ : ℂ) ^ 2 *
          ∑ v₁, ∑ v₂, ∑ z₁, ∑ z₂,
            f₁ z₁ * f₂ z₂ *
              omegaPow q (-dotSym z₁ (e₁ i - v₁) - dotSym z₂ ((Function.update e₁ i v₁) j - v₂)) *
              ψ (Function.update (Function.update e₁ i v₁) j v₂) := by
      simp only [opBlock, blockMat]
      have hfactor :
          (∑ v₁ : Sym q ℓ, ((((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z₁, omegaPow q (-dotSym z₁ (e₁ i - v₁)) * f₁ z₁) *
            ∑ v₂ : Sym q ℓ, ((((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z₂, omegaPow q (-dotSym z₂ ((Function.update e₁ i v₁) j - v₂)) * f₂ z₂) *
              ψ (Function.update (Function.update e₁ i v₁) j v₂)) =
          (((q : ℝ) ^ ℓ)⁻¹ : ℂ) ^ 2 *
            ∑ v₁ : Sym q ℓ, ∑ v₂ : Sym q ℓ, ∑ z₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ,
              f₁ z₁ * f₂ z₂ *
                omegaPow q (-dotSym z₁ (e₁ i - v₁) - dotSym z₂ ((Function.update e₁ i v₁) j - v₂)) *
                ψ (Function.update (Function.update e₁ i v₁) j v₂) := by
        have hstep1 : ∀ v₁ : Sym q ℓ,
            ((((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z₁, omegaPow q (-dotSym z₁ (e₁ i - v₁)) * f₁ z₁) *
              ∑ v₂ : Sym q ℓ, ((((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z₂, omegaPow q (-dotSym z₂ ((Function.update e₁ i v₁) j - v₂)) * f₂ z₂) *
                ψ (Function.update (Function.update e₁ i v₁) j v₂) =
            (((q : ℝ) ^ ℓ)⁻¹ : ℂ) ^ 2 *
              ∑ v₂ : Sym q ℓ, ∑ z₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ,
                f₁ z₁ * f₂ z₂ *
                  omegaPow q (-dotSym z₁ (e₁ i - v₁) - dotSym z₂ ((Function.update e₁ i v₁) j - v₂)) *
                  ψ (Function.update (Function.update e₁ i v₁) j v₂) := by
          intro v₁
          have hp : (∑ v₂ : Sym q ℓ, ((((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z₂, omegaPow q (-dotSym z₂ ((Function.update e₁ i v₁) j - v₂)) * f₂ z₂) *
                ψ (Function.update (Function.update e₁ i v₁) j v₂)) =
              (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ v₂ : Sym q ℓ, (∑ z₂, omegaPow q (-dotSym z₂ ((Function.update e₁ i v₁) j - v₂)) * f₂ z₂) *
                ψ (Function.update (Function.update e₁ i v₁) j v₂) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v₂ _ => by ring
          rw [hp]
          have hpull : ((((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z₁, omegaPow q (-dotSym z₁ (e₁ i - v₁)) * f₁ z₁) *
                ((((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ v₂, (∑ z₂, omegaPow q (-dotSym z₂ ((Function.update e₁ i v₁) j - v₂)) * f₂ z₂) *
                  ψ (Function.update (Function.update e₁ i v₁) j v₂)) =
              (((q : ℝ) ^ ℓ)⁻¹ : ℂ) ^ 2 *
                ((∑ z₁, omegaPow q (-dotSym z₁ (e₁ i - v₁)) * f₁ z₁) *
                  ∑ v₂, (∑ z₂, omegaPow q (-dotSym z₂ ((Function.update e₁ i v₁) j - v₂)) * f₂ z₂) *
                    ψ (Function.update (Function.update e₁ i v₁) j v₂)) := by ring
          rw [hpull]
          refine congrArg (fun x => (((q : ℝ) ^ ℓ)⁻¹ : ℂ) ^ 2 * x) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [sub_eq_add_neg (-dotSym z₁ (e₁ i - v₁)), omegaPow_add]
          ring
        simp_rw [hstep1, ← Finset.mul_sum]
      exact hfactor
    rw [hop]
    have hmul_out : star (ψ e₁) * ((((q : ℝ) ^ ℓ)⁻¹ : ℂ) ^ 2 *
          ∑ v₁, ∑ v₂, ∑ z₁, ∑ z₂,
            f₁ z₁ * f₂ z₂ *
              omegaPow q (-dotSym z₁ (e₁ i - v₁) - dotSym z₂ ((Function.update e₁ i v₁) j - v₂)) *
              ψ (Function.update (Function.update e₁ i v₁) j v₂)) =
        (((q : ℝ) ^ ℓ)⁻¹ : ℂ) ^ 2 *
          ∑ v₁, ∑ v₂, ∑ z₁, ∑ z₂,
            star (ψ e₁) * ψ (Function.update (Function.update e₁ i v₁) j v₂) * f₁ z₁ * f₂ z₂ *
              omegaPow q (-dotSym z₁ (e₁ i - v₁) - dotSym z₂ ((Function.update e₁ i v₁) j - v₂)) := by
      rw [mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ => by ring
    rw [hmul_out]
    refine congrArg (fun x => (((q : ℝ) ^ ℓ)⁻¹ : ℂ) ^ 2 * x) ?_
    -- Two sequential Equiv.subLeft bijections: w₁ = e₁ i - v₁, w₂ = (e₁ - deltaVec i w₁) j - v₂
    have hRHS_reord :
        (∑ z₁ : Sym q ℓ, ∑ w₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ, ∑ w₂ : Sym q ℓ,
          star (ψ e₁) * ψ (e₁ - deltaVec i w₁ - deltaVec j w₂) * f₁ z₁ * f₂ z₂ *
            omegaPow q (-dotSym z₁ w₁ - dotSym z₂ w₂)) =
        ∑ w₁ : Sym q ℓ, ∑ w₂ : Sym q ℓ, ∑ z₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ,
          star (ψ e₁) * ψ (e₁ - deltaVec i w₁ - deltaVec j w₂) * f₁ z₁ * f₂ z₂ *
            omegaPow q (-dotSym z₁ w₁ - dotSym z₂ w₂) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      trans (∑ z₁ : Sym q ℓ, ∑ w₂ : Sym q ℓ, ∑ z₂ : Sym q ℓ,
        star (ψ e₁) * ψ (e₁ - deltaVec i w₁ - deltaVec j w₂) * f₁ z₁ * f₂ z₂ *
          omegaPow q (-dotSym z₁ w₁ - dotSym z₂ w₂))
      · exact Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hRHS_reord]
    rw [sum_subLeft_eq (e₁ i)]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    rw [sum_subLeft_eq ((e₁ - deltaVec i w₁) j)]
    refine Finset.sum_congr rfl fun w₂ _ => ?_
    have hup1 : Function.update e₁ i (e₁ i - w₁) = e₁ - deltaVec i w₁ := hupdate e₁ i w₁
    have hup2 : Function.update (e₁ - deltaVec i w₁) j ((e₁ - deltaVec i w₁) j - w₂) =
        e₁ - deltaVec i w₁ - deltaVec j w₂ := hupdate (e₁ - deltaVec i w₁) j w₂
    rw [hup1, hup2, sub_sub_cancel, sub_sub_cancel]
  simp_rw [hRHS, ← Finset.mul_sum]

/-! ### Fourier unitarity and operator norm of `opBlock` -/

noncomputable def fourierInv {q ℓ : ℕ} [Fact q.Prime] (v : Sym q ℓ → ℂ) : Sym q ℓ → ℂ :=
  fun z => (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) * ∑ e : Sym q ℓ, omegaPow q (dotSym z e) * v e

lemma fourierSym_fourierInv {q ℓ : ℕ} [Fact q.Prime] (u : Sym q ℓ → ℂ) (e : Sym q ℓ) :
    fourierSym (fourierInv u) e = u e := by
  have hq0 : (q : ℕ) ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hqpow : ((q : ℂ) ^ ℓ) ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr hq0)
  have hsqrt : (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) = (((q : ℝ) ^ ℓ)⁻¹ : ℂ) := by
    have hn : 0 ≤ (q : ℝ) ^ ℓ := by positivity
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hn]
    push_cast; rfl
  simp only [fourierSym, fourierInv]
  have h1 : (∑ z : Sym q ℓ, omegaPow q (-dotSym e z) *
        ((((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) * ∑ c : Sym q ℓ, omegaPow q (dotSym z c) * u c)) =
      (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) *
        ∑ c : Sym q ℓ, u c * ∑ z : Sym q ℓ, omegaPow q (dotSym z (c - e)) := by
    have hp : ∀ z : Sym q ℓ, omegaPow q (-dotSym e z) *
          ((((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) * ∑ c : Sym q ℓ, omegaPow q (dotSym z c) * u c) =
        (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) * ∑ c : Sym q ℓ,
          u c * omegaPow q (dotSym z (c - e)) := by
      intro z
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      have hd : dotSym z (c - e) = -dotSym e z + dotSym z c := by
        rw [dotSym_sub_right, dotSym_comm e z]; ring
      rw [hd, omegaPow_add]; ring
    simp_rw [hp, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
  rw [h1, ← mul_assoc, hsqrt]
  simp_rw [sum_omegaPow_dotSym]
  rw [Finset.sum_eq_single e]
  · simp only [sub_self, ↓reduceIte]
    push_cast
    rw [mul_left_comm, inv_mul_cancel₀ hqpow, mul_one]
  · intro c _ hc
    have hne : c - e ≠ 0 := sub_ne_zero.mpr hc
    simp [hne]
  · simp

lemma fourierInv_fourierSym {q ℓ : ℕ} [Fact q.Prime] (u : Sym q ℓ → ℂ) (z : Sym q ℓ) :
    fourierInv (fourierSym u) z = u z := by
  have hq0 : (q : ℕ) ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hqpow : ((q : ℂ) ^ ℓ) ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr hq0)
  have hsqrt : (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) = (((q : ℝ) ^ ℓ)⁻¹ : ℂ) := by
    have hn : 0 ≤ (q : ℝ) ^ ℓ := by positivity
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hn]
    push_cast; rfl
  simp only [fourierSym, fourierInv]
  have h1 : (∑ e : Sym q ℓ, omegaPow q (dotSym z e) *
        ((((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) * ∑ c : Sym q ℓ, omegaPow q (-dotSym e c) * u c)) =
      (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) *
        ∑ c : Sym q ℓ, u c * ∑ e : Sym q ℓ, omegaPow q (dotSym e (z - c)) := by
    have hp : ∀ e : Sym q ℓ, omegaPow q (dotSym z e) *
          ((((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) * ∑ c : Sym q ℓ, omegaPow q (-dotSym e c) * u c) =
        (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) * ∑ c : Sym q ℓ,
          u c * omegaPow q (dotSym e (z - c)) := by
      intro e
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      have hd : dotSym e (z - c) = dotSym z e + -dotSym e c := by
        rw [dotSym_sub_right, dotSym_comm z e]; ring
      rw [hd, omegaPow_add]; ring
    simp_rw [hp, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
  rw [h1, ← mul_assoc, hsqrt]
  simp_rw [sum_omegaPow_dotSym]
  rw [Finset.sum_eq_single z]
  · simp only [sub_self, ↓reduceIte]
    push_cast
    rw [mul_left_comm, inv_mul_cancel₀ hqpow, mul_one]
  · intro c _ hc
    have hne : z - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    simp [hne]
  · simp

lemma fourierSym_inner {q ℓ : ℕ} [Fact q.Prime] (a b : Sym q ℓ → ℂ) :
    ∑ e : Sym q ℓ, star (fourierSym a e) * fourierSym b e = ∑ z : Sym q ℓ, star (a z) * b z := by
  have hq0 : (q : ℕ) ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hqpow : ((q : ℂ) ^ ℓ) ≠ 0 := pow_ne_zero ℓ (Nat.cast_ne_zero.mpr hq0)
  have hsqrt : (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) = (((q : ℝ) ^ ℓ)⁻¹ : ℂ) := by
    have hn : 0 ≤ (q : ℝ) ^ ℓ := by positivity
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hn]
    push_cast; rfl
  have hst : ∀ e, star (fourierSym a e) = (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) *
      ∑ z : Sym q ℓ, star (a z) * omegaPow q (dotSym e z) := by
    intro e
    simp only [fourierSym, star_mul, star_sum, Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Complex.star_def, ← omegaPow_neg, neg_neg, mul_comm]
  simp_rw [hst, fourierSym]
  have h1 : (∑ e : Sym q ℓ,
        ((((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) * ∑ z₁, star (a z₁) * omegaPow q (dotSym e z₁)) *
        ((((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) * ∑ z₂, omegaPow q (-dotSym e z₂) * b z₂)) =
      (((q : ℝ) ^ ℓ)⁻¹ : ℂ) *
        ∑ z₁ : Sym q ℓ, ∑ z₂ : Sym q ℓ, star (a z₁) * b z₂ *
          ∑ e : Sym q ℓ, omegaPow q (dotSym e (z₁ - z₂)) := by
    have hexp : ∀ e,
        ((((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) * ∑ z₁, star (a z₁) * omegaPow q (dotSym e z₁)) *
        ((((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) * ∑ z₂, omegaPow q (-dotSym e z₂) * b z₂) =
        (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z₁, ∑ z₂,
          star (a z₁) * b z₂ * omegaPow q (dotSym e (z₁ - z₂)) := by
      intro e
      calc _ = (((q : ℝ) ^ ℓ)⁻¹ : ℂ) *
            ((∑ z₁, star (a z₁) * omegaPow q (dotSym e z₁)) *
              (∑ z₂, omegaPow q (-dotSym e z₂) * b z₂)) := by rw [← hsqrt]; ring
        _ = _ := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun z₂ _ => ?_
            rw [dotSym_sub_right, sub_eq_add_neg, omegaPow_add]
            ring
    simp_rw [hexp, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z₂ _ => ?_
    rw [← Finset.mul_sum]
  rw [h1]
  simp_rw [sum_omegaPow_dotSym]
  have hsing : ∀ z₁ : Sym q ℓ,
      (∑ z₂ : Sym q ℓ, star (a z₁) * b z₂ * if z₁ - z₂ = 0 then ((q : ℂ) ^ ℓ) else 0) =
      ((q : ℂ) ^ ℓ) * (star (a z₁) * b z₁) := by
    intro z₁
    rw [Finset.sum_eq_single z₁]
    · simp only [sub_self, ↓reduceIte]; ring
    · intro z₂ _ hne
      have h : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      simp [h]
    · simp
  simp_rw [hsing, ← Finset.mul_sum, ← mul_assoc]
  have hinv : (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ((q : ℂ) ^ ℓ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ hqpow
  rw [hinv, one_mul]

lemma fourierInv_inner {q ℓ : ℕ} [Fact q.Prime] (u v : Sym q ℓ → ℂ) :
    ∑ e : Sym q ℓ, star (u e) * v e = ∑ z : Sym q ℓ, star (fourierInv u z) * fourierInv v z := by
  have h := fourierSym_inner (fourierInv u) (fourierInv v)
  have hu : fourierSym (fourierInv u) = u := funext (fourierSym_fourierInv u)
  have hv : fourierSym (fourierInv v) = v := funext (fourierSym_fourierInv v)
  rw [hu, hv] at h
  exact h

lemma blockMat_apply_eq_fourierSym {q ℓ : ℕ} [Fact q.Prime]
    (f : Sym q ℓ → ℂ) (u : Sym q ℓ → ℂ) (v : Sym q ℓ) :
    ∑ w : Sym q ℓ, blockMat q ℓ f v w * u w = fourierSym (fun z => f z * fourierInv u z) v := by
  have hsqrt : (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) = (((q : ℝ) ^ ℓ)⁻¹ : ℂ) := by
    have hn : 0 ≤ (q : ℝ) ^ ℓ := by positivity
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hn]
    push_cast; rfl
  simp only [blockMat, fourierSym, fourierInv]
  have h1 : (∑ w : Sym q ℓ, (((q : ℝ) ^ ℓ)⁻¹ : ℂ) *
        (∑ z : Sym q ℓ, omegaPow q (-dotSym z (v - w)) * f z) * u w) =
      (((q : ℝ) ^ ℓ)⁻¹ : ℂ) *
        ∑ z : Sym q ℓ, omegaPow q (-dotSym v z) * f z * ∑ w : Sym q ℓ, omegaPow q (dotSym z w) * u w := by
    have hp : ∀ w : Sym q ℓ,
        (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * (∑ z : Sym q ℓ, omegaPow q (-dotSym z (v - w)) * f z) * u w =
        (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z : Sym q ℓ,
          omegaPow q (-dotSym v z) * f z * (omegaPow q (dotSym z w) * u w) := by
      intro w
      calc (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * (∑ z : Sym q ℓ, omegaPow q (-dotSym z (v - w)) * f z) * u w
          = (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ((∑ z : Sym q ℓ, omegaPow q (-dotSym z (v - w)) * f z) * u w) :=
              mul_assoc _ _ _
        _ = (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * ∑ z : Sym q ℓ, omegaPow q (-dotSym z (v - w)) * f z * u w := by
              rw [Finset.sum_mul]
        _ = _ := by
              congr 1
              refine Finset.sum_congr rfl fun z _ => ?_
              have hd : -dotSym z (v - w) = -dotSym v z + dotSym z w := by
                rw [dotSym_sub_right, dotSym_comm z v]; ring
              rw [hd, omegaPow_add]; ring
    simp_rw [hp, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.mul_sum]
  rw [h1, ← hsqrt, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => by ring

lemma sum_blockMat_normSq_le {q ℓ : ℕ} [Fact q.Prime]
    (f : Sym q ℓ → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (u : Sym q ℓ → ℂ) :
    ∑ v : Sym q ℓ, ‖∑ w : Sym q ℓ, blockMat q ℓ f v w * u w‖ ^ 2 ≤ ∑ w : Sym q ℓ, ‖u w‖ ^ 2 := by
  have hnorm : ∀ x : ℂ, (‖x‖ ^ 2 : ℂ) = star x * x := fun x => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have heqC : ((∑ v : Sym q ℓ, ‖∑ w : Sym q ℓ, blockMat q ℓ f v w * u w‖ ^ 2 : ℝ) : ℂ) =
      ((∑ z : Sym q ℓ, ‖f z‖ ^ 2 * ‖fourierInv u z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [blockMat_apply_eq_fourierSym, hnorm, fourierSym_inner]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_mul]
    calc star (fourierInv u z) * star (f z) * (f z * fourierInv u z)
        = (star (f z) * f z) * (star (fourierInv u z) * fourierInv u z) := by ring
      _ = _ := by rw [← hnorm (f z), ← hnorm (fourierInv u z)]
  have heq : ∑ v : Sym q ℓ, ‖∑ w : Sym q ℓ, blockMat q ℓ f v w * u w‖ ^ 2 =
      ∑ z : Sym q ℓ, ‖f z‖ ^ 2 * ‖fourierInv u z‖ ^ 2 := Complex.ofReal_injective heqC
  have hinv_eqC : ((∑ z : Sym q ℓ, ‖fourierInv u z‖ ^ 2 : ℝ) : ℂ) =
      ((∑ w : Sym q ℓ, ‖u w‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [hnorm]
    exact (fourierInv_inner u u).symm
  have hinv_eq : ∑ z : Sym q ℓ, ‖fourierInv u z‖ ^ 2 = ∑ w : Sym q ℓ, ‖u w‖ ^ 2 :=
    Complex.ofReal_injective hinv_eqC
  rw [heq, ← hinv_eq]
  refine Finset.sum_le_sum fun z _ => ?_
  have hfz : ‖f z‖ ^ 2 ≤ 1 := by
    have h0 : 0 ≤ ‖f z‖ := norm_nonneg _
    nlinarith [hf z]
  exact mul_le_of_le_one_left (sq_nonneg _) hfz

def splitCoord' (n : ℕ) (α : Type*) (i : Fin n) :
    (Fin n → α) ≃ α × ({k : Fin n // k ≠ i} → α) where
  toFun e := (e i, fun k => e k.1)
  invFun p k := if h : k = i then p.1 else p.2 ⟨k, h⟩
  left_inv e := funext fun k => by by_cases h : k = i <;> simp [h]
  right_inv p := Prod.ext (by simp) (funext fun k => by simp [k.2])

lemma l2norm_opBlock_le {q ℓ : ℕ} [Fact q.Prime] (i : Fin (q - 1))
    (f : Sym q ℓ → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (ψ : (Fin (q - 1) → Sym q ℓ) → ℂ) :
    l2norm (opBlock i f ψ) ≤ l2norm ψ := by
  simp only [l2norm]
  refine Real.sqrt_le_sqrt ?_
  let E := splitCoord' (q - 1) (Sym q ℓ) i
  have hL : (∑ e, ‖opBlock i f ψ e‖ ^ 2) =
      ∑ r : {k : Fin (q - 1) // k ≠ i} → Sym q ℓ, ∑ a : Sym q ℓ,
        ‖∑ v : Sym q ℓ, blockMat q ℓ f a v * ψ (E.symm (v, r))‖ ^ 2 := by
    rw [← (Fintype.sum_equiv E.symm _ (fun e => ‖opBlock i f ψ e‖ ^ 2) fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
    have ha : (E.symm (a, r)) i = a := by simp [E, splitCoord']
    have hup : ∀ v, Function.update (E.symm (a, r)) i v = E.symm (v, r) := by
      intro v
      ext k
      by_cases hk : k = i
      · subst hk; simp [E, splitCoord']
      · simp [E, splitCoord', hk]
    simp only [opBlock, ha, hup]
  have hR : (∑ e, ‖ψ e‖ ^ 2) =
      ∑ r : {k : Fin (q - 1) // k ≠ i} → Sym q ℓ, ∑ v : Sym q ℓ, ‖ψ (E.symm (v, r))‖ ^ 2 := by
    rw [← (Fintype.sum_equiv E.symm _ (fun e => ‖ψ e‖ ^ 2) fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hL, hR]
  refine Finset.sum_le_sum fun r _ => ?_
  exact sum_blockMat_normSq_le f hf (fun v => ψ (E.symm (v, r)))

lemma opBlock_hermitian {q ℓ : ℕ} [Fact q.Prime] (i : Fin (q - 1))
    (f : Sym q ℓ → ℂ) (hf : ∀ z, star (f z) = f z)
    (ψ₁ ψ₂ : (Fin (q - 1) → Sym q ℓ) → ℂ) :
    ∑ e : Fin (q - 1) → Sym q ℓ, star (opBlock i f ψ₁ e) * ψ₂ e =
      ∑ e : Fin (q - 1) → Sym q ℓ, star (ψ₁ e) * opBlock i f ψ₂ e := by
  have hbm : ∀ a b, star (blockMat q ℓ f a b) = blockMat q ℓ f b a := by
    intro a b
    have hc : star (((q : ℝ) ^ ℓ)⁻¹ : ℂ) = (((q : ℝ) ^ ℓ)⁻¹ : ℂ) := by
      have : (((q : ℝ) ^ ℓ)⁻¹ : ℂ) = ((((q : ℝ) ^ ℓ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.star_def, Complex.conj_ofReal]
    simp only [blockMat, star_mul, star_sum, hc]
    rw [mul_comm _ (((q : ℝ) ^ ℓ)⁻¹ : ℂ)]
    refine congrArg (fun x => (((q : ℝ) ^ ℓ)⁻¹ : ℂ) * x) (Finset.sum_congr rfl fun z _ => ?_)
    rw [hf z, ← omegaPow_neg]
    have hd : -(-dotSym z (a - b)) = -dotSym z (b - a) := by
      rw [dotSym_sub_right, dotSym_sub_right]; ring
    rw [hd, mul_comm]
  let E := splitCoord' (q - 1) (Sym q ℓ) i
  have hL : (∑ e, star (opBlock i f ψ₁ e) * ψ₂ e) =
      ∑ r : {k : Fin (q - 1) // k ≠ i} → Sym q ℓ, ∑ a : Sym q ℓ, ∑ v : Sym q ℓ,
        blockMat q ℓ f v a * star (ψ₁ (E.symm (v, r))) * ψ₂ (E.symm (a, r)) := by
    rw [← (Fintype.sum_equiv E.symm _ (fun e => star (opBlock i f ψ₁ e) * ψ₂ e) fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => ?_
    have ha : (E.symm (a, r)) i = a := by simp [E, splitCoord']
    have hup : ∀ v, Function.update (E.symm (a, r)) i v = E.symm (v, r) := by
      intro v; ext k; by_cases hk : k = i <;> simp [E, splitCoord', hk]
    simp only [opBlock, ha, hup, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [star_mul, hbm a v]
    ring
  have hR : (∑ e, star (ψ₁ e) * opBlock i f ψ₂ e) =
      ∑ r : {k : Fin (q - 1) // k ≠ i} → Sym q ℓ, ∑ v : Sym q ℓ, ∑ a : Sym q ℓ,
        blockMat q ℓ f v a * star (ψ₁ (E.symm (v, r))) * ψ₂ (E.symm (a, r)) := by
    rw [← (Fintype.sum_equiv E.symm _ (fun e => star (ψ₁ e) * opBlock i f ψ₂ e) fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun v _ => ?_
    have hv : (E.symm (v, r)) i = v := by simp [E, splitCoord']
    have hup : ∀ a, Function.update (E.symm (v, r)) i a = E.symm (a, r) := by
      intro a; ext k; by_cases hk : k = i <;> simp [E, splitCoord', hk]
    simp only [opBlock, hv, hup, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hL, hR]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_comm

lemma l2norm_add_le {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    l2norm (u + v) ≤ l2norm u + l2norm v := by
  have hnorm : l2norm u = ‖WithLp.equiv 2 (ι → ℂ) |>.symm u‖ := by
    simp only [l2norm, EuclideanSpace.norm_eq]
    rfl
  rw [hnorm]
  have h1 : l2norm (u + v) = ‖(WithLp.equiv 2 (ι → ℂ) |>.symm u) +
      (WithLp.equiv 2 (ι → ℂ) |>.symm v)‖ := by
    simp only [l2norm, EuclideanSpace.norm_eq]
    rfl
  have h2 : l2norm v = ‖WithLp.equiv 2 (ι → ℂ) |>.symm v‖ := by
    simp only [l2norm, EuclideanSpace.norm_eq]
    rfl
  rw [h1, h2]
  exact norm_add_le _ _

lemma l2norm_sub_le {ι : Type} [Fintype ι] (u v : ι → ℂ) :
    l2norm (u - v) ≤ l2norm u + l2norm v := by
  have h : u - v = u + (-v) := sub_eq_add_neg u v
  rw [h]
  have hneg : l2norm (-v) = l2norm v := by
    simp only [l2norm, Pi.neg_apply, norm_neg]
  exact (l2norm_add_le u (-v)).trans (by rw [hneg])

lemma l2norm_smul {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) :
    l2norm (c • v) = ‖c‖ * l2norm v := by
  simp only [l2norm, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c)]

lemma l2norm_sum_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (s : Finset κ) (f : κ → ι → ℂ) :
    l2norm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, l2norm (f k) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [l2norm]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l2norm_add_le _ _).trans (add_le_add le_rfl ih)

/-! ### Product state stats and mean value bounds -/

noncomputable def indS {q ℓ : ℕ} (S : Fin (q - 1) → Finset (Sym q ℓ))
    (i : Fin (q - 1)) (z : Sym q ℓ) : ℂ := by
  classical
  exact if z ∈ S i then 1 else 0

lemma indS_star {q ℓ : ℕ} (S : Fin (q - 1) → Finset (Sym q ℓ))
    (i : Fin (q - 1)) (z : Sym q ℓ) : star (indS S i z) = indS S i z := by
  classical
  simp only [indS]
  split_ifs <;> simp

lemma indS_norm_le {q ℓ : ℕ} (S : Fin (q - 1) → Finset (Sym q ℓ))
    (i : Fin (q - 1)) (z : Sym q ℓ) : ‖indS S i z‖ ≤ 1 := by
  classical
  simp only [indS]
  split_ifs <;> norm_num

noncomputable def psiFactor {q ℓ : ℕ} [Fact q.Prime] (lam : ℝ)
    (S : Fin (q - 1) → Finset (Sym q ℓ)) (i : Fin (q - 1)) (v : Sym q ℓ) : ℂ := by
  classical
  exact (((Real.sqrt (1 - thetaOf q ℓ lam) : ℝ) : ℂ) * (if v = 0 then 1 else 0) +
    ((Real.sqrt (thetaOf q ℓ lam) : ℝ) : ℂ) * hHat S i v)

noncomputable def muVal (q ℓ : ℕ) (lam : ℝ) : ℝ :=
  (1 - thetaOf q ℓ lam) * rhoL q ℓ +
    2 * Real.sqrt (thetaOf q ℓ lam * (1 - thetaOf q ℓ lam) * rhoL q ℓ * (1 - rhoL q ℓ)) +
    thetaOf q ℓ lam * (1 - rhoL q ℓ)

lemma rhoL_bounds {q ℓ : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) :
    0 < rhoL q ℓ ∧ rhoL q ℓ < 1 ∧ 0 < 1 - rhoL q ℓ := by
  have hqp : (3 : ℝ) ≤ (q : ℝ) ^ ℓ := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    calc (3 : ℝ) ≤ q := this
      _ = (q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℝ) ^ ℓ := pow_le_pow_right₀ (by linarith) hℓ
  simp only [rhoL]
  have hnum : 0 < (q : ℝ) ^ ℓ - 1 := by linarith
  refine ⟨div_pos hnum (by positivity), ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · have : 0 < 1 - ((q : ℝ) ^ ℓ - 1) / (2 * (q : ℝ) ^ ℓ) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    exact this

lemma thetaOf_bounds {q ℓ : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ)
    {lam : ℝ} (hlam : 0 < lam) (hlam' : lam < 1 / 4) :
    0 < thetaOf q ℓ lam ∧ thetaOf q ℓ lam < 1 / 4 ∧ 0 < 1 - thetaOf q ℓ lam := by
  have hqp : (3 : ℝ) ≤ (q : ℝ) ^ ℓ := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    calc (3 : ℝ) ≤ q := this
      _ = (q : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℝ) ^ ℓ := pow_le_pow_right₀ (by linarith) hℓ
  have hinv : ((q : ℝ) ^ ℓ)⁻¹ ≤ 1 / 3 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) hqp
  have hinv0 : 0 < ((q : ℝ) ^ ℓ)⁻¹ := by positivity
  have hsq : (((q : ℝ) ^ ℓ)⁻¹) ^ 2 ≤ 1 / 9 := by nlinarith
  have hsq0 : 0 < (((q : ℝ) ^ ℓ)⁻¹) ^ 2 := by positivity
  simp only [thetaOf]
  refine ⟨?_, ?_, ?_⟩
  · exact mul_pos hlam (by linarith)
  · nlinarith
  · nlinarith

lemma muVal_bounds {q ℓ : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ)
    {lam : ℝ} (hlam : 0 < lam) (hlam' : lam < 1 / 4) :
    0 ≤ muVal q ℓ lam ∧ muVal q ℓ lam ≤ 1 ∧
      betaOf lam - ((q : ℝ) ^ ℓ)⁻¹ ≤ muVal q ℓ lam := by
  obtain ⟨hρ0, hρ1, hρ1'⟩ := rhoL_bounds (q := q) (ℓ := ℓ) hq hℓ
  obtain ⟨hθ0, hθ1, hθ1'⟩ := thetaOf_bounds (q := q) (ℓ := ℓ) hq hℓ hlam hlam'
  set ρ := rhoL q ℓ
  set θ := thetaOf q ℓ lam
  set δ := ((q : ℝ) ^ ℓ)⁻¹
  have hnonneg : 0 ≤ muVal q ℓ lam := by
    simp only [muVal]
    positivity
  have hle1 : muVal q ℓ lam ≤ 1 := by
    have ham : 2 * Real.sqrt (θ * (1 - θ) * ρ * (1 - ρ)) ≤
        (1 - θ) * (1 - ρ) + θ * ρ := by
      have h1 : 0 ≤ (1 - θ) * (1 - ρ) := mul_nonneg hθ1'.le hρ1'.le
      have h2 : 0 ≤ θ * ρ := mul_nonneg hθ0.le hρ0.le
      have hprod : θ * (1 - θ) * ρ * (1 - ρ) = ((1 - θ) * (1 - ρ)) * (θ * ρ) := by ring
      rw [hprod]
      have hsq := two_mul_le_add_sq (Real.sqrt ((1 - θ) * (1 - ρ))) (Real.sqrt (θ * ρ))
      rw [Real.sqrt_mul h1]
      rw [Real.sq_sqrt h1, Real.sq_sqrt h2] at hsq
      linarith
    simp only [muVal]
    linarith
  have hlb : betaOf lam - δ ≤ muVal q ℓ lam := by
    have hqp : (3 : ℝ) ≤ (q : ℝ) ^ ℓ := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      calc (3 : ℝ) ≤ q := this
        _ = (q : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q : ℝ) ^ ℓ := pow_le_pow_right₀ (by linarith) hℓ
    have hδ0 : 0 < δ := by positivity
    have hδle : δ ≤ 1 / 3 := by
      rw [show δ = 1 / (q : ℝ) ^ ℓ from inv_eq_one_div _]
      exact one_div_le_one_div_of_le (by positivity) hqp
    have hδsq : δ ^ 2 ≤ δ / 2 := by nlinarith
    have hρ_eq : ρ = (1 - δ) / 2 := by
      simp only [ρ, rhoL, δ]
      have hqpn : (q : ℝ) ^ ℓ ≠ 0 := by positivity
      field_simp [hqpn]
    have h1ρ_eq : 1 - ρ = (1 + δ) / 2 := by linarith
    have hθ_eq : θ = lam * (1 - δ ^ 2) := rfl
    have hlin : (1 - θ) * ρ + θ * (1 - ρ) ≥ 1 / 2 - δ / 2 := by
      rw [h1ρ_eq, hρ_eq]
      nlinarith [hθ0.le]
    have hrad : θ * (1 - θ) * ρ * (1 - ρ) ≥ lam * (1 - lam) * ((1 - δ ^ 2) / 2) ^ 2 := by
      have hρprod : ρ * (1 - ρ) = (1 - δ ^ 2) / 4 := by
        rw [h1ρ_eq, hρ_eq]; ring
      have h1θ : 1 - θ ≥ 1 - lam := by
        rw [hθ_eq]
        nlinarith [sq_nonneg δ]
      have h1δ2 : 0 ≤ 1 - δ ^ 2 := by nlinarith
      rw [show θ * (1 - θ) * ρ * (1 - ρ) = (θ * (ρ * (1 - ρ))) * (1 - θ) by ring, hρprod, hθ_eq]
      have hleft : lam * (1 - δ ^ 2) * ((1 - δ ^ 2) / 4) * (1 - lam) ≤
          lam * (1 - δ ^ 2) * ((1 - δ ^ 2) / 4) * (1 - lam * (1 - δ ^ 2)) := by
        rw [← hθ_eq]
        refine mul_le_mul_of_nonneg_left h1θ ?_
        positivity
      nlinarith [mul_nonneg hlam.le h1δ2, sq_nonneg (1 - δ ^ 2), hleft]
    have hsqrt : 2 * Real.sqrt (θ * (1 - θ) * ρ * (1 - ρ)) ≥
        Real.sqrt (lam * (1 - lam)) * (1 - δ ^ 2) := by
      have h1 : Real.sqrt (lam * (1 - lam) * ((1 - δ ^ 2) / 2) ^ 2) ≤
          Real.sqrt (θ * (1 - θ) * ρ * (1 - ρ)) := Real.sqrt_le_sqrt hrad
      have h1δ2 : 0 ≤ (1 - δ ^ 2) / 2 := by nlinarith
      rw [Real.sqrt_mul (by nlinarith), Real.sqrt_sq h1δ2] at h1
      linarith
    have hsqrt_le1 : Real.sqrt (lam * (1 - lam)) ≤ 1 := by
      rw [Real.sqrt_le_one]
      nlinarith
    have hsub : Real.sqrt (lam * (1 - lam)) * (1 - δ ^ 2) ≥ Real.sqrt (lam * (1 - lam)) - δ / 2 := by
      nlinarith [Real.sqrt_nonneg (lam * (1 - lam))]
    simp only [muVal, betaOf]
    linarith
  exact ⟨hnonneg, hle1, hlb⟩

lemma psiFactor_stats {q ℓ : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ)
    {lam : ℝ} (hlam : 0 < lam) (hlam' : lam < 1 / 4)
    (S : Fin (q - 1) → Finset (Sym q ℓ)) (hS : IsInstance S) (i : Fin (q - 1)) :
    let φ := psiFactor lam S i
    let Dφ := fun v => ∑ w : Sym q ℓ, blockMat q ℓ (indS S i) v w * φ w
    (∑ v, star (φ v) * φ v = 1) ∧
    (∑ v, star (φ v) * Dφ v = (muVal q ℓ lam : ℂ)) ∧
    (∑ v, star (Dφ v) * Dφ v = (muVal q ℓ lam : ℂ)) := by
  intro φ Dφ
  obtain ⟨hρ0, hρ1, hρ1'⟩ := rhoL_bounds (q := q) (ℓ := ℓ) hq hℓ
  obtain ⟨hθ0, hθ1, hθ1'⟩ := thetaOf_bounds (q := q) (ℓ := ℓ) hq hℓ hlam hlam'
  have hodd : q ^ ℓ % 2 = 1 := by
    have hqodd : q % 2 = 1 := by
      have hp := Fact.out (p := q.Prime)
      rcases hp.eq_two_or_odd with rfl | h
      · omega
      · exact h
    rw [Nat.pow_mod, hqodd, one_pow, Nat.one_mod]
  have hScard : ((S i).card : ℝ) = ((q : ℝ) ^ ℓ - 1) / 2 := by
    have h1 : (S i).card = (q ^ ℓ - 1) / 2 := hS i
    have h2 : 2 * ((q ^ ℓ - 1) / 2) = q ^ ℓ - 1 := by omega
    have h3 : (2 : ℝ) * ((S i).card : ℝ) = (q : ℝ) ^ ℓ - 1 := by
      have hq1 : 1 ≤ q ^ ℓ := Nat.one_le_pow _ _ (Fact.out : q.Prime).pos
      exact_mod_cast (by rw [h1]; omega : 2 * (S i).card = q ^ ℓ - 1)
    linarith
  have hSdiv : ((S i).card : ℝ) / (q : ℝ) ^ ℓ = rhoL q ℓ := by
    rw [hScard, rhoL]
    have hqpn : (q : ℝ) ^ ℓ ≠ 0 := by positivity
    field_simp [hqpn]
  have hcardS : (Finset.univ : Finset (Sym q ℓ)).card = q ^ ℓ := by
    simp [ZMod.card]
  have hg_sum : ∑ z : Sym q ℓ, gFun S i z = 0 := by
    simp only [gFun, ← Finset.sum_div]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
    simp only [Finset.sum_const, hcardS, nsmul_eq_mul, mul_one]
    have hS_eq : ((S i).card : ℝ) = (q : ℝ) ^ ℓ * rhoL q ℓ := by
      rw [← hSdiv]
      field_simp [(by positivity : (q : ℝ) ^ ℓ ≠ 0)]
    rw [hS_eq]
    simp
  have hg_sq : ∑ z : Sym q ℓ, gFun S i z ^ 2 = (q : ℝ) ^ ℓ := by
    have hsum1 : ∑ z : Sym q ℓ, ((if z ∈ S i then (1 : ℝ) else 0) - rhoL q ℓ) ^ 2 =
        (q : ℝ) ^ ℓ * (rhoL q ℓ * (1 - rhoL q ℓ)) := by
      have hterm : ∀ z : Sym q ℓ, ((if z ∈ S i then (1 : ℝ) else 0) - rhoL q ℓ) ^ 2 =
          (1 - 2 * rhoL q ℓ) * (if z ∈ S i then 1 else 0) + rhoL q ℓ ^ 2 := by
        intro z; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
        Finset.univ_inter]
      simp only [Finset.sum_const, hcardS, nsmul_eq_mul, mul_one]
      have hS_eq : ((S i).card : ℝ) = (q : ℝ) ^ ℓ * rhoL q ℓ := by
        rw [← hSdiv]
        field_simp [(by positivity : (q : ℝ) ^ ℓ ≠ 0)]
      rw [hS_eq]
      push_cast
      ring
    simp only [gFun, div_pow, ← Finset.sum_div, hsum1, Real.sq_sqrt (mul_pos hρ0 hρ1').le]
    have hne : rhoL q ℓ * (1 - rhoL q ℓ) ≠ 0 := (mul_pos hρ0 hρ1').ne'
    field_simp [hne]
  have hfourier_φ : ∀ z : Sym q ℓ,
      fourierInv φ z =
        (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
          (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z) : ℝ) : ℂ) := by
    intro z
    have h0 : fourierInv (fun w : Sym q ℓ => if w = 0 then (1 : ℂ) else 0) z =
        (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ : ℝ) : ℂ) := by
      simp only [fourierInv]
      rw [Finset.sum_eq_single 0]
      · have : dotSym z (0 : Sym q ℓ) = 0 := by simp [dotSym]
        simp [this, omegaPow_zero]
      · intro w _ hw; simp [hw]
      · simp
    have h1 : fourierInv (hHat S i) z = hVec S i z := by
      exact fourierInv_fourierSym (hVec S i) z
    have hlin : fourierInv φ z =
        ((Real.sqrt (1 - thetaOf q ℓ lam) : ℝ) : ℂ) *
          fourierInv (fun w => if w = 0 then 1 else 0) z +
        ((Real.sqrt (thetaOf q ℓ lam) : ℝ) : ℂ) * fourierInv (hHat S i) z := by
      simp only [φ, psiFactor, fourierInv]
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [mul_add]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hlin, h0, h1, hVec]
    push_cast; ring
  have hfourier_Dφ : ∀ z : Sym q ℓ, fourierInv Dφ z = indS S i z * fourierInv φ z := by
    intro z
    have hD : Dφ = fourierSym (fun w => indS S i w * fourierInv φ w) :=
      funext (blockMat_apply_eq_fourierSym (indS S i) φ)
    rw [hD, fourierInv_fourierSym]
  have h1 : ∑ v, star (φ v) * φ v = 1 := by
    rw [fourierInv_inner]
    simp_rw [hfourier_φ, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum]
    have hreal : ∑ z : Sym q ℓ, ((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
          (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z)) *
        ((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
          (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z)) = 1 := by
      have hsq : ∀ z : Sym q ℓ,
          ((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
            (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z)) *
          ((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
            (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z)) =
          ((q : ℝ) ^ ℓ)⁻¹ * ((1 - thetaOf q ℓ lam) +
            2 * Real.sqrt (1 - thetaOf q ℓ lam) * Real.sqrt (thetaOf q ℓ lam) * gFun S i z +
            thetaOf q ℓ lam * gFun S i z ^ 2) := by
        intro z
        have hsqrt : (Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ * (Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ = ((q : ℝ) ^ ℓ)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
        have hs1 := Real.mul_self_sqrt hθ1'.le
        have hs2 := Real.mul_self_sqrt hθ0.le
        calc _ = ((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ * (Real.sqrt ((q : ℝ) ^ ℓ))⁻¹) *
              ((Real.sqrt (1 - thetaOf q ℓ lam) * Real.sqrt (1 - thetaOf q ℓ lam)) +
                2 * Real.sqrt (1 - thetaOf q ℓ lam) * Real.sqrt (thetaOf q ℓ lam) * gFun S i z +
                (Real.sqrt (thetaOf q ℓ lam) * Real.sqrt (thetaOf q ℓ lam)) * gFun S i z ^ 2) := by ring
          _ = _ := by rw [hsqrt, hs1, hs2]
      simp_rw [hsq, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hg_sum, hg_sq]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, nsmul_eq_mul, mul_zero, add_zero]
      have hqpn : (q : ℝ) ^ ℓ ≠ 0 := by positivity
      push_cast
      field_simp [hqpn]
      ring
    rw [hreal, Complex.ofReal_one]
  have hS_sum : ∑ z ∈ S i,
      ((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
        (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z)) ^ 2 =
      muVal q ℓ lam := by
    have hterm : ∀ z ∈ S i,
        ((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
          (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z)) ^ 2 =
        ((q : ℝ) ^ ℓ)⁻¹ * (muVal q ℓ lam / rhoL q ℓ) := by
      intro z hz
      have hg : gFun S i z = (1 - rhoL q ℓ) / Real.sqrt (rhoL q ℓ * (1 - rhoL q ℓ)) := by
        simp [gFun, hz]
      have hsqrt : (Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ ^ 2 = ((q : ℝ) ^ ℓ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      rw [mul_pow, hsqrt, hg]
      congr 1
      have hden : Real.sqrt (rhoL q ℓ * (1 - rhoL q ℓ)) ^ 2 = rhoL q ℓ * (1 - rhoL q ℓ) :=
        Real.sq_sqrt (mul_pos hρ0 hρ1').le
      have hprod : Real.sqrt (thetaOf q ℓ lam * (1 - thetaOf q ℓ lam) * rhoL q ℓ * (1 - rhoL q ℓ)) =
          Real.sqrt (1 - thetaOf q ℓ lam) * Real.sqrt (thetaOf q ℓ lam) *
            Real.sqrt (rhoL q ℓ * (1 - rhoL q ℓ)) := by
        rw [show thetaOf q ℓ lam * (1 - thetaOf q ℓ lam) * rhoL q ℓ * (1 - rhoL q ℓ) =
            (1 - thetaOf q ℓ lam) * thetaOf q ℓ lam * (rhoL q ℓ * (1 - rhoL q ℓ)) by ring]
        rw [Real.sqrt_mul (mul_nonneg hθ1'.le hθ0.le), Real.sqrt_mul hθ1'.le]
      simp only [muVal]
      rw [hprod]
      have hs1 := Real.sq_sqrt hθ1'.le
      have hs2 := Real.sq_sqrt hθ0.le
      have hne1 : rhoL q ℓ ≠ 0 := hρ0.ne'
      have hne2 : Real.sqrt (rhoL q ℓ * (1 - rhoL q ℓ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos hρ0 hρ1')).ne'
      field_simp [hne1, hne2]
      rw [add_sq]
      simp only [mul_pow, hden, hs1, hs2]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [← mul_assoc, mul_comm ((S i).card : ℝ), ← div_eq_inv_mul, hSdiv]
    have hne : rhoL q ℓ ≠ 0 := hρ0.ne'
    field_simp [hne]
  have h2 : ∑ v, star (φ v) * Dφ v = (muVal q ℓ lam : ℂ) := by
    rw [fourierInv_inner]
    simp_rw [hfourier_Dφ, hfourier_φ, indS, Complex.star_def, Complex.conj_ofReal]
    have hif : ∀ z : Sym q ℓ,
        (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
          (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z) : ℝ) : ℂ) *
        ((if z ∈ S i then (1 : ℂ) else 0) *
          (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
            (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z) : ℝ) : ℂ)) =
        if z ∈ S i then
          ((((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
            (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z)) ^ 2 : ℝ) : ℂ)
        else 0 := by
      intro z
      split_ifs <;> push_cast <;> ring
    simp_rw [hif, Finset.sum_ite_mem, Finset.univ_inter, ← Complex.ofReal_sum, hS_sum]
  have h3 : ∑ v, star (Dφ v) * Dφ v = (muVal q ℓ lam : ℂ) := by
    rw [fourierInv_inner]
    simp_rw [hfourier_Dφ, hfourier_φ, indS, star_mul]
    have hif : ∀ z : Sym q ℓ,
        (star (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
          (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z) : ℝ) : ℂ) *
          star (if z ∈ S i then (1 : ℂ) else 0)) *
        ((if z ∈ S i then (1 : ℂ) else 0) *
          (((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
            (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z) : ℝ) : ℂ)) =
        if z ∈ S i then
          ((((Real.sqrt ((q : ℝ) ^ ℓ))⁻¹ *
            (Real.sqrt (1 - thetaOf q ℓ lam) + Real.sqrt (thetaOf q ℓ lam) * gFun S i z)) ^ 2 : ℝ) : ℂ)
        else 0 := by
      intro z
      rw [Complex.star_def, Complex.conj_ofReal]
      split_ifs with hz
      · simp; ring
      · simp
    simp_rw [hif, Finset.sum_ite_mem, Finset.univ_inter, ← Complex.ofReal_sum, hS_sum]
  exact ⟨h1, h2, h3⟩

lemma l2norm_PsiState_eq_one {q ℓ : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ)
    {lam : ℝ} (hlam : 0 < lam) (hlam' : lam < 1 / 4)
    (S : Fin (q - 1) → Finset (Sym q ℓ)) (hS : IsInstance S) :
    l2norm (PsiState lam S) = 1 := by
  have hprod : ∀ e : Fin (q - 1) → Sym q ℓ, PsiState lam S e = ∏ i, psiFactor lam S i (e i) := by
    intro e; rfl
  have hsqC : ((l2norm (PsiState lam S) ^ 2 : ℝ) : ℂ) = 1 := by
    have hnorm : ∀ x : ℂ, (‖x‖ ^ 2 : ℂ) = star x * x := fun x => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [l2norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    push_cast
    simp_rw [hnorm, hprod, star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i v => star (psiFactor lam S i v) * psiFactor lam S i v)]
    refine Finset.prod_eq_one fun i _ => ?_
    exact (psiFactor_stats hq hℓ hlam hlam' S hS i).1
  have hsq : l2norm (PsiState lam S) ^ 2 = 1 := Complex.ofReal_injective hsqC
  nlinarith [Real.sqrt_nonneg (∑ x, ‖PsiState lam S x‖ ^ 2),
    show 0 ≤ l2norm (PsiState lam S) from Real.sqrt_nonneg _]

noncomputable def Mop {q ℓ : ℕ} [Fact q.Prime] (lam : ℝ)
    (S : Fin (q - 1) → Finset (Sym q ℓ))
    (ψ : (Fin (q - 1) → Sym q ℓ) → ℂ) : (Fin (q - 1) → Sym q ℓ) → ℂ :=
  (∑ i : Fin (q - 1), opBlock i (indS S i) ψ) -
    ((((q : ℝ) - 1) * muVal q ℓ lam : ℝ) : ℂ) • ψ

lemma l2norm_PsiState_Mop {q ℓ : ℕ} [Fact q.Prime] (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ)
    {lam : ℝ} (hlam : 0 < lam) (hlam' : lam < 1 / 4)
    (S : Fin (q - 1) → Finset (Sym q ℓ)) (hS : IsInstance S) :
    l2norm (Mop lam S (PsiState lam S)) ^ 2 ≤ ((q : ℝ) - 1) / 4 := by
  let μ : ℂ := (muVal q ℓ lam : ℂ)
  let D' : Fin (q - 1) → (Fin (q - 1) → Sym q ℓ) → ℂ :=
    fun i => opBlock i (indS S i) (PsiState lam S) - μ • PsiState lam S
  have hMop_eq : Mop lam S (PsiState lam S) = ∑ i : Fin (q - 1), D' i := by
    ext e
    simp only [Mop, D', Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.smul_apply,
      smul_eq_mul]
    have hq1 : ((q - 1 : ℕ) : ℂ) = ((q : ℂ) - 1) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hq1]
    push_cast
    simp only [μ]
    ring
  have hD'_prod : ∀ i (e : Fin (q - 1) → Sym q ℓ),
      D' i e = ((∑ w : Sym q ℓ, blockMat q ℓ (indS S i) (e i) w * psiFactor lam S i w) -
          μ * psiFactor lam S i (e i)) *
        ∏ k ∈ Finset.univ.erase i, psiFactor lam S k (e k) := by
    intro i e
    have hPsi : ∀ v : Sym q ℓ, PsiState lam S (Function.update e i v) =
        psiFactor lam S i v * ∏ k ∈ Finset.univ.erase i, psiFactor lam S k (e k) := by
      intro v
      change (∏ k : Fin (q - 1), psiFactor lam S k (Function.update e i v k)) = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hPsi_e : PsiState lam S e =
        psiFactor lam S i (e i) * ∏ k ∈ Finset.univ.erase i, psiFactor lam S k (e k) := by
      have := hPsi (e i)
      simpa [Function.update_eq_self] using this
    simp only [D', Pi.sub_apply, opBlock, hPsi, Pi.smul_apply, smul_eq_mul, hPsi_e]
    rw [sub_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun _ _ => by ring
    · ring
  have hcross : ∀ i j : Fin (q - 1),
      ∑ e : Fin (q - 1) → Sym q ℓ, star (D' i e) * D' j e =
        if i = j then (muVal q ℓ lam * (1 - muVal q ℓ lam) : ℂ) else 0 := by
    intro i j
    let g_i : Fin (q - 1) → Sym q ℓ → ℂ := fun k v =>
      if k = i then (∑ w, blockMat q ℓ (indS S i) v w * psiFactor lam S i w) - μ * psiFactor lam S i v
      else psiFactor lam S k v
    let g_j : Fin (q - 1) → Sym q ℓ → ℂ := fun k v =>
      if k = j then (∑ w, blockMat q ℓ (indS S j) v w * psiFactor lam S j w) - μ * psiFactor lam S j v
      else psiFactor lam S k v
    have hDi : ∀ e, D' i e = ∏ k : Fin (q - 1), g_i k (e k) := by
      intro e
      rw [hD'_prod i e, ← Finset.mul_prod_erase Finset.univ (fun k => g_i k (e k)) (Finset.mem_univ i)]
      simp only [g_i, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [Finset.ne_of_mem_erase hk]
    have hDj : ∀ e, D' j e = ∏ k : Fin (q - 1), g_j k (e k) := by
      intro e
      rw [hD'_prod j e, ← Finset.mul_prod_erase Finset.univ (fun k => g_j k (e k)) (Finset.mem_univ j)]
      simp only [g_j, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      simp only [g_j, Finset.ne_of_mem_erase hk, ↓reduceIte]
    simp_rw [hDi, hDj, star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun k v => star (g_i k v) * g_j k v)]
    split_ifs with hij
    · subst hij
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest : ∏ k ∈ Finset.univ.erase i, ∑ v, star (g_i k v) * g_i k v = 1 := by
        refine Finset.prod_eq_one fun k hk => ?_
        have hki : k ≠ i := Finset.ne_of_mem_erase hk
        simp only [g_i, hki, ↓reduceIte]
        exact (psiFactor_stats hq hℓ hlam hlam' S hS k).1
      rw [hrest, mul_one]
      have hst := psiFactor_stats hq hℓ hlam hlam' S hS i
      simp only [g_i, g_j, ↓reduceIte]
      have hexp : ∀ v : Sym q ℓ,
          star ((∑ w, blockMat q ℓ (indS S i) v w * psiFactor lam S i w) - μ * psiFactor lam S i v) *
            ((∑ w, blockMat q ℓ (indS S i) v w * psiFactor lam S i w) - μ * psiFactor lam S i v) =
          star (∑ w, blockMat q ℓ (indS S i) v w * psiFactor lam S i w) *
              (∑ w, blockMat q ℓ (indS S i) v w * psiFactor lam S i w) -
            μ * (star (∑ w, blockMat q ℓ (indS S i) v w * psiFactor lam S i w) * psiFactor lam S i v) -
            star μ * (star (psiFactor lam S i v) * (∑ w, blockMat q ℓ (indS S i) v w * psiFactor lam S i w)) +
            (star μ * μ) * (star (psiFactor lam S i v) * psiFactor lam S i v) := by
        intro v
        rw [star_sub, star_mul]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hconj : ∑ v, star (∑ w, blockMat q ℓ (indS S i) v w * psiFactor lam S i w) * psiFactor lam S i v = μ := by
        have h := congrArg star hst.2.1
        simp only [star_sum, star_mul, μ, Complex.star_def, Complex.conj_ofReal] at h ⊢
        rw [← h]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Complex.star_def, star_star, mul_comm]
      have hμstar : star μ = μ := by simp [μ, Complex.conj_ofReal]
      rw [hst.2.2, hconj, hst.2.1, hst.1, hμstar]
      simp only [μ]
      push_cast; ring
    · refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hst := psiFactor_stats hq hℓ hlam hlam' S hS i
      simp only [g_i, g_j, ↓reduceIte, hij]
      have hexp : ∀ v : Sym q ℓ,
          star ((∑ w, blockMat q ℓ (indS S i) v w * psiFactor lam S i w) - μ * psiFactor lam S i v) *
            psiFactor lam S i v =
          star (∑ w, blockMat q ℓ (indS S i) v w * psiFactor lam S i w) * psiFactor lam S i v -
            star μ * (star (psiFactor lam S i v) * psiFactor lam S i v) := by
        intro v; rw [star_sub, star_mul]; ring
      simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hconj : ∑ v, star (∑ w, blockMat q ℓ (indS S i) v w * psiFactor lam S i w) * psiFactor lam S i v = μ := by
        have h := congrArg star hst.2.1
        simp only [star_sum, star_mul, μ, Complex.star_def, Complex.conj_ofReal] at h ⊢
        rw [← h]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Complex.star_def, star_star, mul_comm]
      have hμstar : star μ = μ := by simp [μ, Complex.conj_ofReal]
      rw [hconj, hst.1, hμstar, mul_one, sub_self]
  have hnormSqC : ((l2norm (Mop lam S (PsiState lam S)) ^ 2 : ℝ) : ℂ) =
      ((∑ i : Fin (q - 1), muVal q ℓ lam * (1 - muVal q ℓ lam) : ℝ) : ℂ) := by
    have hnorm : ∀ x : ℂ, (‖x‖ ^ 2 : ℂ) = star x * x := fun x => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [l2norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    push_cast
    simp_rw [hnorm, hMop_eq, Finset.sum_apply, star_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have hrow : ∑ j : Fin (q - 1), ∑ e : Fin (q - 1) → Sym q ℓ, star (D' i e) * D' j e =
        (muVal q ℓ lam * (1 - muVal q ℓ lam) : ℂ) := by
      simp_rw [hcross]
      simp
    exact hrow
  have hnormSq : l2norm (Mop lam S (PsiState lam S)) ^ 2 =
      ∑ _i : Fin (q - 1), muVal q ℓ lam * (1 - muVal q ℓ lam) := Complex.ofReal_injective hnormSqC
  rw [hnormSq]
  have hbound : muVal q ℓ lam * (1 - muVal q ℓ lam) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (muVal q ℓ lam - 1 / 2)]
  calc ∑ _i : Fin (q - 1), muVal q ℓ lam * (1 - muVal q ℓ lam)
      ≤ ∑ _i : Fin (q - 1), (1 / 4 : ℝ) := Finset.sum_le_sum fun _ _ => hbound
    _ = ((q - 1 : ℕ) : ℝ) * (1 / 4 : ℝ) := by simp
    _ = ((q : ℝ) - 1) / 4 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]; ring

lemma Vmap_Mop_eq {q ℓ : ℕ} [Fact q.Prime] (hq : 5 ≤ q) (hℓ : 1 ≤ ℓ)
    (lam : ℝ) (S : Fin (q - 1) → Finset (Sym q ℓ)) :
    ∑ u : Fin (Kdim q ℓ) → ZMod q,
      ((score S u : ℝ) - ((q : ℝ) - 1) * muVal q ℓ lam) ^ 2 * pOut lam S u =
      l2norm (Mop lam S (PhiState lam S)) ^ 2 := by
  let Φ := PhiState lam S
  have hsupp : ∀ e, e ∉ ball (ℓ := ℓ) (dUnique q) → Φ e = 0 := by
    intro e he
    simp only [Φ, PhiState]
    have hnot : ¬ (blockWt e : ℤ) ≤ dUnique q := by
      simpa only [ball, Finset.mem_filter, Finset.mem_univ, true_and] using he
    simp [hnot]
  let c : ℂ := ((q : ℂ) - 1) * (muVal q ℓ lam : ℂ)
  have hscore : ∀ u : Fin (Kdim q ℓ) → ZMod q,
      ((score S u : ℂ)) = ∑ i : Fin (q - 1), indS S i (codeword (evalPt q) u i) := by
    intro u
    simp only [score, indS, Finset.sum_boole, Finset.card_eq_sum_ones, Nat.cast_sum]
  have hq0pos : 0 < q - 1 := by omega
  let i0 : Fin (q - 1) := ⟨0, hq0pos⟩
  have hid : opBlock i0 (fun _ => 1) Φ = Φ := opBlock_one i0 Φ
  have hLHS_C :
      ((∑ u : Fin (Kdim q ℓ) → ZMod q,
          ((score S u : ℝ) - ((q : ℝ) - 1) * muVal q ℓ lam) ^ 2 * pOut lam S u : ℝ) : ℂ) =
      ∑ e : Fin (q - 1) → Sym q ℓ, star (Mop lam S Φ e) * Mop lam S Φ e := by
    have hpOutC : ∀ u, (pOut lam S u : ℂ) = star (Vmap Φ u) * Vmap Φ u := by
      intro u
      simp only [pOut, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, Φ]
    push_cast
    simp_rw [hpOutC, hscore]
    change ∑ u : Fin (Kdim q ℓ) → ZMod q,
        ((∑ i : Fin (q - 1), indS S i (codeword (evalPt q) u i)) - c) ^ 2 *
          (star (Vmap Φ u) * Vmap Φ u) =
      ∑ e : Fin (q - 1) → Sym q ℓ, star (Mop lam S Φ e) * Mop lam S Φ e
    have hexpL : ∀ u : Fin (Kdim q ℓ) → ZMod q,
        ((∑ i : Fin (q - 1), indS S i (codeword (evalPt q) u i)) - c) ^ 2 *
          (star (Vmap Φ u) * Vmap Φ u) =
        (∑ i : Fin (q - 1), ∑ j : Fin (q - 1),
          indS S i (codeword (evalPt q) u i) * indS S j (codeword (evalPt q) u j) *
            (star (Vmap Φ u) * Vmap Φ u)) -
        2 * c * (∑ i : Fin (q - 1),
          indS S i (codeword (evalPt q) u i) * (1 : ℂ) * (star (Vmap Φ u) * Vmap Φ u)) +
        c ^ 2 * ((1 : ℂ) * (1 : ℂ) * (star (Vmap Φ u) * Vmap Φ u)) := by
      intro u
      have hs : (∑ i : Fin (q - 1), indS S i (codeword (evalPt q) u i)) *
            (∑ j : Fin (q - 1), indS S j (codeword (evalPt q) u j)) =
          ∑ i : Fin (q - 1), ∑ j : Fin (q - 1),
            indS S i (codeword (evalPt q) u i) * indS S j (codeword (evalPt q) u j) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      have hsq : ((∑ i : Fin (q - 1), indS S i (codeword (evalPt q) u i)) - c) ^ 2 =
          (∑ i : Fin (q - 1), ∑ j : Fin (q - 1),
            indS S i (codeword (evalPt q) u i) * indS S j (codeword (evalPt q) u j)) -
          2 * c * (∑ i : Fin (q - 1), indS S i (codeword (evalPt q) u i) * 1) + c ^ 2 * (1 * 1) := by
        rw [sub_sq, sq, hs]
        simp only [mul_one]
        ring
      rw [hsq, add_mul, sub_mul]
      congr 1
      · congr 1
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
        · rw [mul_assoc, Finset.mul_sum, Finset.sum_mul]
          congr 1
          rw [Finset.mul_sum]
      · ring
    simp_rw [hexpL, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hL1 :
        (∑ u, ∑ i, ∑ j, indS S i (codeword (evalPt q) u i) * indS S j (codeword (evalPt q) u j) *
          (star (Vmap Φ u) * Vmap Φ u)) =
        ∑ i, ∑ j, ∑ e, star (opBlock i (indS S i) Φ e) * opBlock j (indS S j) Φ e := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Vmap_twoBody_general hq hℓ Φ hsupp (indS S i) (indS S j) i j]
      exact (opBlock_hermitian i (indS S i) (indS_star S i) Φ (opBlock j (indS S j) Φ)).symm
    have hL2 :
        (∑ u, ∑ i, indS S i (codeword (evalPt q) u i) * (1 : ℂ) * (star (Vmap Φ u) * Vmap Φ u)) =
        ∑ i, ∑ e, star (opBlock i (indS S i) Φ e) * Φ e := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Vmap_twoBody_general hq hℓ Φ hsupp (indS S i) (fun _ => 1) i i0, hid]
      exact (opBlock_hermitian i (indS S i) (indS_star S i) Φ Φ).symm
    have hL3 :
        (∑ u, (1 : ℂ) * (1 : ℂ) * (star (Vmap Φ u) * Vmap Φ u)) = ∑ e, star (Φ e) * Φ e := by
      rw [Vmap_twoBody_general hq hℓ Φ hsupp (fun _ => 1) (fun _ => 1) i0 i0, hid, hid]
    rw [hL1, hL2, hL3]
    -- Now expand RHS: ∑ e, star (Mop lam S Φ e) * Mop lam S Φ e
    have hc_star : star c = c := by simp [c, Complex.conj_ofReal]
    have hL2_alt :
        (∑ i, ∑ e, star (opBlock i (indS S i) Φ e) * Φ e) =
        ∑ i, ∑ e, star (Φ e) * opBlock i (indS S i) Φ e := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact opBlock_hermitian i (indS S i) (indS_star S i) Φ Φ
    have hR :
        (∑ e : Fin (q - 1) → Sym q ℓ, star (Mop lam S Φ e) * Mop lam S Φ e) =
        (∑ i, ∑ j, ∑ e, star (opBlock i (indS S i) Φ e) * opBlock j (indS S j) Φ e) -
        2 * c * (∑ i, ∑ e, star (opBlock i (indS S i) Φ e) * Φ e) +
        c ^ 2 * (∑ e, star (Φ e) * Φ e) := by
      have hexpR : ∀ e : Fin (q - 1) → Sym q ℓ,
          star (Mop lam S Φ e) * Mop lam S Φ e =
          (∑ i, ∑ j, star (opBlock i (indS S i) Φ e) * opBlock j (indS S j) Φ e) -
          c * (∑ i, star (opBlock i (indS S i) Φ e) * Φ e) -
          c * (∑ i, star (Φ e) * opBlock i (indS S i) Φ e) +
          c ^ 2 * (star (Φ e) * Φ e) := by
        intro e
        have hc_eq : ((((q : ℝ) - 1) * muVal q ℓ lam : ℝ) : ℂ) = c := by
          simp only [c]; push_cast; rfl
        have hM : Mop lam S Φ e = (∑ i, opBlock i (indS S i) Φ e) - c * Φ e := by
          simp [Mop, hc_eq]
        have hMst : star (Mop lam S Φ e) = (∑ i, star (opBlock i (indS S i) Φ e)) - c * star (Φ e) := by
          rw [hM, star_sub, star_sum, star_mul, hc_star, mul_comm (star (Φ e)) c]
        rw [hMst, hM]
        have h1 : (∑ i, star (opBlock i (indS S i) Φ e)) * (∑ j, opBlock j (indS S j) Φ e) =
            ∑ i, ∑ j, star (opBlock i (indS S i) Φ e) * opBlock j (indS S j) Φ e := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        have h2 : (∑ i, star (opBlock i (indS S i) Φ e)) * Φ e =
            ∑ i, star (opBlock i (indS S i) Φ e) * Φ e := Finset.sum_mul _ _ _
        have h3 : star (Φ e) * (∑ i, opBlock i (indS S i) Φ e) =
            ∑ i, star (Φ e) * opBlock i (indS S i) Φ e := Finset.mul_sum _ _ _
        calc ((∑ i, star (opBlock i (indS S i) Φ e)) - c * star (Φ e)) *
              ((∑ j, opBlock j (indS S j) Φ e) - c * Φ e)
            = (∑ i, star (opBlock i (indS S i) Φ e)) * (∑ j, opBlock j (indS S j) Φ e) -
              c * ((∑ i, star (opBlock i (indS S i) Φ e)) * Φ e) -
              c * (star (Φ e) * (∑ j, opBlock j (indS S j) Φ e)) +
              c ^ 2 * (star (Φ e) * Φ e) := by ring
          _ = _ := by rw [h1, h2, h3]
      simp_rw [hexpR, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hS1 : (∑ e, ∑ i, ∑ j, star (opBlock i (indS S i) Φ e) * opBlock j (indS S j) Φ e) =
          ∑ i, ∑ j, ∑ e, star (opBlock i (indS S i) Φ e) * opBlock j (indS S j) Φ e := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      have hS2 : (∑ e, c * ∑ i, star (opBlock i (indS S i) Φ e) * Φ e) =
          c * ∑ i, ∑ e, star (opBlock i (indS S i) Φ e) * Φ e := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      have hS3 : (∑ e, c * ∑ i, star (Φ e) * opBlock i (indS S i) Φ e) =
          c * ∑ i, ∑ e, star (Φ e) * opBlock i (indS S i) Φ e := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      have hS4 : (∑ e, c ^ 2 * (star (Φ e) * Φ e)) = c ^ 2 * ∑ e, star (Φ e) * Φ e :=
        (Finset.mul_sum _ _ _).symm
      rw [hS1, hS2, hS3, hS4, ← hL2_alt]
      ring
    exact hR.symm
  have hRHS_C : ((l2norm (Mop lam S (PhiState lam S)) ^ 2 : ℝ) : ℂ) =
      ∑ e : Fin (q - 1) → Sym q ℓ, star (Mop lam S Φ e) * Mop lam S Φ e := by
    have hnorm : ∀ x : ℂ, (‖x‖ ^ 2 : ℂ) = star x * x := fun x => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    simp only [l2norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    push_cast
    simp_rw [hnorm]
    rfl
  exact Complex.ofReal_injective (hLHS_C.trans hRHS_C.symm)

end Helpers

theorem solution (α lam : ℝ) (hα : 0 < α) (hα' : α < alphaStar) (hlam : 0 < lam)
    (hlam' : lam < 1 / 4) (hβ : α < betaOf lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q ℓ : ℕ) [Fact q.Prime], 3 ≤ q → 1 ≤ ℓ →
      ∀ S : Fin (q - 1) → Finset (Sym q ℓ), IsInstance S →
        ∑ u ∈ Finset.univ.filter (fun u : Fin (Kdim q ℓ) → ZMod q =>
            (score S u : ℝ) < α * ((q : ℝ) - 1)), pOut lam S u ≤ C / ((q : ℝ) - 1) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h41⟩ := claim_4_1 α lam hα hα' hlam hlam' hβ
  set Δ : ℝ := betaOf lam - α
  have hΔ : 0 < Δ := sub_pos.mpr hβ
  set q₀ : ℕ := max 5 (Nat.ceil (2 / Δ))
  have hq₀_pos : (0 : ℝ) < q₀ := by
    have : 5 ≤ q₀ := le_max_left _ _
    exact_mod_cast (by omega : 0 < q₀)
  set Kexp : ℝ := 2 * C₁ / (c₁ * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKexp : 0 < Kexp := by positivity
  set Ctail : ℝ := (1 / 2 + Kexp) ^ 2 / (Δ / 2) ^ 2
  have hCtail : 0 < Ctail := by positivity
  refine ⟨max (q₀ : ℝ) Ctail, lt_max_of_lt_left hq₀_pos, ?_⟩
  intro q ℓ _ hq hℓ S hS
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hqm1_ge1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rcases lt_or_ge q q₀ with hlt | hge
  · -- Small q: 3 ≤ q < q₀
    have hsum_le_norm : ∑ u ∈ Finset.univ.filter (fun u : Fin (Kdim q ℓ) → ZMod q =>
        (score S u : ℝ) < α * ((q : ℝ) - 1)), pOut lam S u ≤ 1 := by
      have hsub : ∑ u ∈ Finset.univ.filter (fun u : Fin (Kdim q ℓ) → ZMod q =>
            (score S u : ℝ) < α * ((q : ℝ) - 1)), pOut lam S u ≤
          ∑ u : Fin (Kdim q ℓ) → ZMod q, pOut lam S u :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
      refine hsub.trans ?_
      by_cases hq5 : 5 ≤ q
      · have hq0pos : 0 < q - 1 := by omega
        let i0 : Fin (q - 1) := ⟨0, hq0pos⟩
        have hsupp : ∀ e, e ∉ ball (ℓ := ℓ) (dUnique q) → PhiState lam S e = 0 := by
          intro e he
          simp only [PhiState]
          have hnot : ¬ (blockWt e : ℤ) ≤ dUnique q := by
            simpa only [ball, Finset.mem_filter, Finset.mem_univ, true_and] using he
          simp [hnot]
        have hVeq : ∑ u : Fin (Kdim q ℓ) → ZMod q, pOut lam S u = l2norm (PhiState lam S) ^ 2 := by
          have hpOutC : ∀ u, (pOut lam S u : ℂ) =
              (1 : ℂ) * (1 : ℂ) * (star (Vmap (PhiState lam S) u) * Vmap (PhiState lam S) u) := by
            intro u
            simp only [pOut, one_mul, Complex.star_def, mul_comm, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          have hC : ((∑ u, pOut lam S u : ℝ) : ℂ) = ((l2norm (PhiState lam S) ^ 2 : ℝ) : ℂ) := by
            rw [l2norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
            push_cast
            simp_rw [hpOutC]
            rw [Vmap_twoBody_general hq5 hℓ (PhiState lam S) hsupp (fun _ => 1) (fun _ => 1) i0 i0,
              opBlock_one, opBlock_one]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          exact Complex.ofReal_injective hC
        have hPhi_le_Psi : l2norm (PhiState lam S) ^ 2 ≤ l2norm (PsiState lam S) ^ 2 := by
          simp only [l2norm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
          refine Finset.sum_le_sum fun e _ => ?_
          simp only [PhiState]
          split_ifs
          · exact le_rfl
          · simp
        rw [hVeq]
        refine hPhi_le_Psi.trans ?_
        rw [l2norm_PsiState_eq_one hq hℓ hlam hlam' S hS]
        norm_num
      · -- q < 5, and q ≥ 3 prime so q = 3
        have hq3 : q = 3 := by
          have hp := Fact.out (p := q.Prime)
          rcases hp.eq_two_or_odd with h2 | hodd <;> omega
        have hPhi0 : ∀ e : Fin (q - 1) → Sym q ℓ, PhiState lam S e = 0 := by
          intro e
          have hneg : ¬ (blockWt e : ℤ) ≤ -1 := by omega
          simp only [PhiState, dUnique, hq3]
          split_ifs with h
          · exact absurd (by norm_num at h; exact h) hneg
          · rfl
        have hsum0 : ∑ u : Fin (Kdim q ℓ) → ZMod q, pOut lam S u = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          simp [pOut, Vmap, hPhi0]
        linarith
    have h1le : 1 ≤ (q₀ : ℝ) / ((q : ℝ) - 1) := by
      rw [le_div_iff₀ hqm1_pos, one_mul]
      have hqle : (q : ℝ) ≤ q₀ := by exact_mod_cast hlt.le
      linarith
    have hdiv : (q₀ : ℝ) / ((q : ℝ) - 1) ≤ max (q₀ : ℝ) Ctail / ((q : ℝ) - 1) :=
      div_le_div_of_nonneg_right (le_max_left _ _) hqm1_pos.le
    exact hsum_le_norm.trans (h1le.trans hdiv)
  · -- Large q: q ≥ q₀ ≥ max 5 ⌈2 / Δ⌉
    have hq5 : 5 ≤ q := le_trans (le_max_left 5 _) hge
    have hq_ge : (2 / Δ : ℝ) ≤ q := by
      have h1 : Nat.ceil (2 / Δ) ≤ q := le_trans (le_max_right 5 _) hge
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hq_pos : (0 : ℝ) < q := by linarith
    have hδ_le : ((q : ℝ) ^ ℓ)⁻¹ ≤ Δ / 2 := by
      have hqp : (q : ℝ) ≤ (q : ℝ) ^ ℓ := by
        calc (q : ℝ) = (q : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (q : ℝ) ^ ℓ := pow_le_pow_right₀ (by linarith) hℓ
      have hqinv : (q : ℝ)⁻¹ ≤ Δ / 2 := by
        rw [inv_eq_one_div, div_le_iff₀ hq_pos]
        have : 2 ≤ Δ * q := by
          rw [div_le_iff₀ hΔ] at hq_ge
          linarith
        linarith
      have hpinv : ((q : ℝ) ^ ℓ)⁻¹ ≤ (q : ℝ)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div]
        exact one_div_le_one_div_of_le hq_pos hqp
      linarith
    obtain ⟨hμ0, hμ1, hμlb⟩ := muVal_bounds (q := q) (ℓ := ℓ) hq hℓ hlam hlam'
    have hμ_ge : α + Δ / 2 ≤ muVal q ℓ lam := by
      have : betaOf lam - ((q : ℝ) ^ ℓ)⁻¹ ≥ betaOf lam - Δ / 2 := by linarith
      have : betaOf lam - Δ / 2 = α + Δ / 2 := by simp [Δ]; ring
      linarith
    have hdiff_lb : ∀ u ∈ Finset.univ.filter (fun u : Fin (Kdim q ℓ) → ZMod q =>
        (score S u : ℝ) < α * ((q : ℝ) - 1)),
        (Δ / 2 * ((q : ℝ) - 1)) ^ 2 ≤ ((score S u : ℝ) - ((q : ℝ) - 1) * muVal q ℓ lam) ^ 2 := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have h1 : (score S u : ℝ) ≤ ((q : ℝ) - 1) * muVal q ℓ lam - Δ / 2 * ((q : ℝ) - 1) := by
        nlinarith
      have h2 : Δ / 2 * ((q : ℝ) - 1) ≤ ((q : ℝ) - 1) * muVal q ℓ lam - (score S u : ℝ) := by linarith
      have h3 : 0 ≤ Δ / 2 * ((q : ℝ) - 1) := by positivity
      have hsq : (Δ / 2 * ((q : ℝ) - 1)) ^ 2 ≤ (((q : ℝ) - 1) * muVal q ℓ lam - (score S u : ℝ)) ^ 2 :=
        sq_le_sq' (by linarith) h2
      have hring : ((score S u : ℝ) - ((q : ℝ) - 1) * muVal q ℓ lam) ^ 2 =
          (((q : ℝ) - 1) * muVal q ℓ lam - (score S u : ℝ)) ^ 2 := by ring
      rw [hring]
      exact hsq
    have hcheb : (Δ / 2 * ((q : ℝ) - 1)) ^ 2 *
        ∑ u ∈ Finset.univ.filter (fun u : Fin (Kdim q ℓ) → ZMod q =>
            (score S u : ℝ) < α * ((q : ℝ) - 1)), pOut lam S u ≤
        l2norm (Mop lam S (PhiState lam S)) ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_right (hdiff_lb u hu) (sq_nonneg _)).trans ?_
      have hsub : ∑ u ∈ Finset.univ.filter (fun u : Fin (Kdim q ℓ) → ZMod q =>
              (score S u : ℝ) < α * ((q : ℝ) - 1)),
            ((score S u : ℝ) - ((q : ℝ) - 1) * muVal q ℓ lam) ^ 2 * pOut lam S u ≤
          ∑ u : Fin (Kdim q ℓ) → ZMod q,
            ((score S u : ℝ) - ((q : ℝ) - 1) * muVal q ℓ lam) ^ 2 * pOut lam S u :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _)
          (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      exact hsub.trans (Vmap_Mop_eq hq5 hℓ lam S).le
    -- Now bound l2norm (Mop Φ) ≤ (1/2 + Kexp) * Real.sqrt (q - 1)
    have hMop_Phi : l2norm (Mop lam S (PhiState lam S)) ≤
        (1 / 2 + Kexp) * Real.sqrt ((q : ℝ) - 1) := by
      have hsplit : Mop lam S (PhiState lam S) =
          Mop lam S (PsiState lam S) - Mop lam S (PsiState lam S - PhiState lam S) := by
        ext e
        simp only [Mop, Pi.sub_apply, opBlock_sub, Finset.sum_sub_distrib, smul_sub]
        ring
      have htri : l2norm (Mop lam S (PhiState lam S)) ≤
          l2norm (Mop lam S (PsiState lam S)) + l2norm (Mop lam S (PsiState lam S - PhiState lam S)) := by
        rw [hsplit]
        exact l2norm_sub_le _ _
      have hPsi_bd : l2norm (Mop lam S (PsiState lam S)) ≤ (1 / 2) * Real.sqrt ((q : ℝ) - 1) := by
        have hsq := l2norm_PsiState_Mop hq hℓ hlam hlam' S hS
        have h1 : l2norm (Mop lam S (PsiState lam S)) ≤ Real.sqrt (((q : ℝ) - 1) / 4) := by
          have hnn : 0 ≤ l2norm (Mop lam S (PsiState lam S)) := Real.sqrt_nonneg _
          rw [← Real.sqrt_sq hnn]
          exact Real.sqrt_le_sqrt hsq
        have h2 : Real.sqrt (((q : ℝ) - 1) / 4) = (1 / 2) * Real.sqrt ((q : ℝ) - 1) := by
          rw [div_eq_mul_inv, Real.sqrt_mul hqm1_pos.le]
          have : Real.sqrt (4⁻¹ : ℝ) = 1 / 2 := by norm_num
          rw [this]; ring
        exact h1.trans_eq h2
      have hdiff_op : ∀ ψ : (Fin (q - 1) → Sym q ℓ) → ℂ,
          l2norm (Mop lam S ψ) ≤ 2 * ((q : ℝ) - 1) * l2norm ψ := by
        intro ψ
        simp only [Mop]
        refine (l2norm_sub_le _ _).trans ?_
        have h1 : l2norm (∑ i : Fin (q - 1), opBlock i (indS S i) ψ) ≤
            ∑ i : Fin (q - 1), l2norm (opBlock i (indS S i) ψ) :=
          l2norm_sum_le Finset.univ _
        have h2 : ∑ i : Fin (q - 1), l2norm (opBlock i (indS S i) ψ) ≤
            ((q : ℝ) - 1) * l2norm ψ := by
          have hs : ∑ _i : Fin (q - 1), l2norm ψ = ((q : ℝ) - 1) * l2norm ψ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [← hs]
          exact Finset.sum_le_sum fun i _ => l2norm_opBlock_le i (indS S i) (indS_norm_le S i) ψ
        have h3 : l2norm (((((q : ℝ) - 1) * muVal q ℓ lam : ℝ) : ℂ) • ψ) ≤
            ((q : ℝ) - 1) * l2norm ψ := by
          rw [l2norm_smul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hqm1_pos.le hμ0)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right hqm1_pos.le hμ1) (Real.sqrt_nonneg _)
        linarith
      have h41_bound := (h41 q ℓ hq hℓ S hS).2
      have hexp_bound : ((q : ℝ) - 1) * (2 : ℝ) ^ (-(c₁ * ((q : ℝ) - 1))) ≤ 1 / (c₁ * Real.log 2) := by
        set t : ℝ := c₁ * Real.log 2 * ((q : ℝ) - 1)
        have ht0 : 0 < t := by positivity
        have het : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
        have h2pow : (2 : ℝ) ^ (c₁ * ((q : ℝ) - 1)) = Real.exp t := by
          rw [Real.rpow_def_of_pos (by norm_num)]
          congr 1; ring
        have h2inv : (2 : ℝ) ^ (-(c₁ * ((q : ℝ) - 1))) = (Real.exp t)⁻¹ := by
          rw [Real.rpow_neg (by norm_num), h2pow]
        rw [h2inv, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos t)]
        calc (q : ℝ) - 1 = t / (c₁ * Real.log 2) := by simp only [t]; field_simp [(by positivity : c₁ * Real.log 2 ≠ 0)]
          _ ≤ Real.exp t / (c₁ * Real.log 2) := div_le_div_of_nonneg_right het (by positivity)
          _ = 1 / (c₁ * Real.log 2) * Real.exp t := by ring
      have hdiff_bd : l2norm (Mop lam S (PsiState lam S - PhiState lam S)) ≤
          Kexp * Real.sqrt ((q : ℝ) - 1) := by
        have h1 := (hdiff_op (PsiState lam S - PhiState lam S)).trans
          (mul_le_mul_of_nonneg_left h41_bound (by positivity))
        have h2 : 2 * ((q : ℝ) - 1) * (C₁ * (2 : ℝ) ^ (-(c₁ * ((q : ℝ) - 1)))) ≤ Kexp := by
          calc 2 * ((q : ℝ) - 1) * (C₁ * (2 : ℝ) ^ (-(c₁ * ((q : ℝ) - 1))))
              = 2 * C₁ * (((q : ℝ) - 1) * (2 : ℝ) ^ (-(c₁ * ((q : ℝ) - 1)))) := by ring
            _ ≤ 2 * C₁ * (1 / (c₁ * Real.log 2)) := mul_le_mul_of_nonneg_left hexp_bound (by positivity)
            _ = Kexp := by simp only [Kexp]; ring
        have hsqrt1 : 1 ≤ Real.sqrt ((q : ℝ) - 1) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt ((q : ℝ) - 1) := Real.sqrt_le_sqrt hqm1_ge1
        calc l2norm (Mop lam S (PsiState lam S - PhiState lam S))
            ≤ Kexp := h1.trans h2
          _ = Kexp * 1 := (mul_one _).symm
          _ ≤ Kexp * Real.sqrt ((q : ℝ) - 1) := mul_le_mul_of_nonneg_left hsqrt1 hKexp.le
      linarith
    have hMop_sq : l2norm (Mop lam S (PhiState lam S)) ^ 2 ≤ (1 / 2 + Kexp) ^ 2 * ((q : ℝ) - 1) := by
      have h0 : 0 ≤ l2norm (Mop lam S (PhiState lam S)) := Real.sqrt_nonneg _
      have hsq : l2norm (Mop lam S (PhiState lam S)) ^ 2 ≤ ((1 / 2 + Kexp) * Real.sqrt ((q : ℝ) - 1)) ^ 2 :=
        sq_le_sq' (by linarith) hMop_Phi
      rw [mul_pow, Real.sq_sqrt hqm1_pos.le] at hsq
      exact hsq
    have hden_pos : 0 < (Δ / 2 * ((q : ℝ) - 1)) ^ 2 := by positivity
    have hfin := hcheb.trans hMop_sq
    rw [← le_div_iff₀' hden_pos] at hfin
    calc ∑ u ∈ Finset.univ.filter (fun u : Fin (Kdim q ℓ) → ZMod q =>
            (score S u : ℝ) < α * ((q : ℝ) - 1)), pOut lam S u
        ≤ ((1 / 2 + Kexp) ^ 2 * ((q : ℝ) - 1)) / (Δ / 2 * ((q : ℝ) - 1)) ^ 2 := hfin
      _ = Ctail / ((q : ℝ) - 1) := by
          simp only [Ctail]
          field_simp [hqm1_pos.ne', hΔ.ne']
      _ ≤ max (q₀ : ℝ) Ctail / ((q : ℝ) - 1) :=
          div_le_div_of_nonneg_right (le_max_right _ _) hqm1_pos.le
