-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.affine_projected_twirl
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:36:58.447575+00:00
-- url     : https://prove2.me/submissions/3e5164a4-46f7-4a5e-92a7-90035a822753

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace TWaux
noncomputable def sitePauli (a b : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (if a = 1 ∧ b = 1 then Complex.I else 1) • pauliXZ a b
lemma I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
lemma iPow_add (a b : ZMod 4) : iPow (a + b) = iPow a * iPow b := by
  unfold iPow
  rw [ZMod.val_add, I_pow_mod, pow_add]
lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide
lemma iPow_zero : iPow 0 = 1 := by simp [iPow]
lemma iPow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    iPow (∑ i ∈ s, f i) = ∏ i ∈ s, iPow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, iPow_add, ih]
lemma iPow_bit (a b : ZMod 2) :
    iPow ((a.val * b.val : ZMod 4)) = if a = 1 ∧ b = 1 then Complex.I else 1 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [iPow, show (((0 : ZMod 2).val : ZMod 4) * ((0 : ZMod 2).val : ZMod 4)).val = 0 from by decide]
    simp
  · rw [iPow, show (((0 : ZMod 2).val : ZMod 4) * ((1 : ZMod 2).val : ZMod 4)).val = 0 from by decide]
    simp
  · rw [iPow, show (((1 : ZMod 2).val : ZMod 4) * ((0 : ZMod 2).val : ZMod 4)).val = 0 from by decide]
    simp
  · rw [iPow, show (((1 : ZMod 2).val : ZMod 4) * ((1 : ZMod 2).val : ZMod 4)).val = 1 from by decide]
    simp
lemma zval1 : (1 : ZMod 2).val = 1 := rfl
lemma ztwo : (2 : ZMod 2) = 0 := rfl
lemma zoneone : (1 : ZMod 2) + 1 = 0 := rfl
lemma zone_ne : (1 : ZMod 2) ≠ 0 := by decide
lemma zzero_ne : (0 : ZMod 2) ≠ 1 := by decide
lemma sum_zmod2 {β : Type*} [AddCommMonoid β] (f : ZMod 2 → β) : ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f
lemma tensorQ_smul {n : ℕ} (c : Fin n → ℂ) (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorQ (fun j => c j • M j) = (∏ j, c j) • tensorQ M := by
  ext a b; simp [tensorQ, Finset.prod_mul_distrib]
lemma pauli_eq_tensor {m : ℕ} (x z : Bits m) :
    pauli x z = tensorQ (fun t => sitePauli (x t) (z t)) := by
  unfold pauli sitePauli dot4
  rw [tensorQ_smul, iPow_sum]
  simp only [iPow_bit]
lemma site_complete (d c a b : ZMod 2) :
    ∑ q : ZMod 2 × ZMod 2, sitePauli q.1 q.2 d c * sitePauli q.1 q.2 a b =
      if c = a ∧ d = b then 2 else 0 := by
  rw [Fintype.sum_prod_type, sum_zmod2, sum_zmod2, sum_zmod2]
  rcases zmod2_cases d with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;>
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sitePauli, pauliXZ, pauliX, pauliZ, sgn, Matrix.mul_apply, zval1, ztwo, zoneone,
      zone_ne, zzero_ne] <;> norm_num [Complex.ext_iff]
lemma prod_site_eq {m : ℕ} (c d a b : Bits m) :
    (∏ t, (if c t = a t ∧ d t = b t then (2 : ℂ) else 0)) =
      if c = a ∧ d = b then (2 : ℂ) ^ m else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; simp
  · apply Finset.prod_eq_zero_iff.mpr
    by_contra hc; push Not at hc
    apply h
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩
    · have := hc t (Finset.mem_univ _); split_ifs at this with h' <;> simp_all
    · have := hc t (Finset.mem_univ _); split_ifs at this with h' <;> simp_all
lemma sum_xz_eq {m : ℕ} (F : Bits m → Bits m → ℂ) :
    ∑ x, ∑ z, F x z = ∑ f : Fin m → ZMod 2 × ZMod 2, F (fun t => (f t).1) (fun t => (f t).2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => ZMod 2)
    (fun _ => ZMod 2)).symm _ _ (fun _ => rfl))
theorem pauli_complete {m : ℕ} (B : Matrix (Bits m) (Bits m) ℂ) :
    ∑ x, ∑ z, (B * pauli x z).trace • pauli x z = ((2 : ℂ) ^ m) • B := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauli_eq_tensor, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  have key : ∀ c d : Bits m, ∑ x : Bits m, ∑ z : Bits m,
      B c d * tensorQ (fun t => sitePauli (x t) (z t)) d c *
        tensorQ (fun t => sitePauli (x t) (z t)) a b =
      B c d * (if c = a ∧ d = b then (2 : ℂ) ^ m else 0) := by
    intro c d
    rw [sum_xz_eq]
    simp only [tensorQ, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [← prod_site_eq]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun t (q : ZMod 2 × ZMod 2) =>
      sitePauli q.1 q.2 (d t) (c t) * sitePauli q.1 q.2 (a t) (b t))]
    simp only [site_complete]
  calc _ = ∑ p : Bits m × Bits m, ∑ q : Bits m × Bits m,
        B q.1 q.2 * tensorQ (fun t => sitePauli (p.1 t) (p.2 t)) q.2 q.1 *
          tensorQ (fun t => sitePauli (p.1 t) (p.2 t)) a b := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ q : Bits m × Bits m, ∑ p : Bits m × Bits m,
        B q.1 q.2 * tensorQ (fun t => sitePauli (p.1 t) (p.2 t)) q.2 q.1 *
          tensorQ (fun t => sitePauli (p.1 t) (p.2 t)) a b := Finset.sum_comm
    _ = ∑ q : Bits m × Bits m, B q.1 q.2 * (if q.1 = a ∧ q.2 = b then (2 : ℂ) ^ m else 0) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← key, Fintype.sum_prod_type]
    _ = 2 ^ m * B a b := by
          rw [Fintype.sum_eq_single (a, b)]
          · simp [mul_comm]
          · intro q hq
            have : ¬ (q.1 = a ∧ q.2 = b) := fun h => hq (Prod.ext h.1 h.2)
            simp [this]
lemma tensorQ_conjTranspose {n : ℕ} (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (tensorQ M)ᴴ = tensorQ (fun j => (M j)ᴴ) := by
  ext a b
  simp [tensorQ, Matrix.conjTranspose_apply, star_prod]
lemma tensorQ_one {n : ℕ} : tensorQ (fun _ : Fin n => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  ext a b
  simp only [tensorQ, Matrix.one_apply]
  rw [Fintype.prod_boole]
  simp only [funext_iff]
  congr 1
lemma pauli_entry_complete {m : ℕ} (a b c d : Bits m) :
    ∑ x : Bits m, ∑ z : Bits m, pauli x z d c * pauli x z a b =
      if c = a ∧ d = b then (2 : ℂ) ^ m else 0 := by
  simp only [pauli_eq_tensor]
  rw [sum_xz_eq]
  simp only [tensorQ]
  rw [← prod_site_eq]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t (q : ZMod 2 × ZMod 2) =>
    sitePauli q.1 q.2 (d t) (c t) * sitePauli q.1 q.2 (a t) (b t))]
  simp only [site_complete]
theorem twirl {m : ℕ} (Y : Matrix (Bits m) (Bits m) ℂ) :
    ∑ x : Bits m, ∑ z : Bits m, pauli x z * Y * pauli x z = ((2 : ℂ) ^ m * Y.trace) • 1 := by
  ext a b
  have e1 : ∀ x z : Bits m, (pauli x z * Y * pauli x z) a b =
      ∑ q : Bits m × Bits m, Y q.1 q.2 * (pauli x z q.2 b * pauli x z a q.1) := by
    intro x z
    rw [Fintype.sum_prod_type, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  calc (∑ x : Bits m, ∑ z : Bits m, pauli x z * Y * pauli x z) a b
      = ∑ p : Bits m × Bits m, ∑ q : Bits m × Bits m,
          Y q.1 q.2 * (pauli p.1 p.2 q.2 b * pauli p.1 p.2 a q.1) := by
        simp only [Matrix.sum_apply, e1, Fintype.sum_prod_type]
    _ = ∑ q : Bits m × Bits m, ∑ p : Bits m × Bits m,
          Y q.1 q.2 * (pauli p.1 p.2 q.2 b * pauli p.1 p.2 a q.1) := by rw [Finset.sum_comm]
    _ = ∑ q : Bits m × Bits m, Y q.1 q.2 * (if b = a ∧ q.2 = q.1 then (2 : ℂ) ^ m else 0) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum, Fintype.sum_prod_type, pauli_entry_complete]
    _ = _ := by
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag]
        rw [Fintype.sum_prod_type]
        by_cases hab : a = b
        · subst hab
          simp [Finset.mul_sum, mul_comm]
        · simp [Ne.symm hab, hab]
lemma site_herm (a b : ZMod 2) : (sitePauli a b)ᴴ = sitePauli a b := by
  ext u v
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [sitePauli, pauliXZ, pauliX, pauliZ, Matrix.conjTranspose_apply, Matrix.mul_apply,
      sum_zmod2, sgn, zval1, zoneone, zone_ne, zzero_ne]
lemma site_sq (a b : ZMod 2) : sitePauli a b * sitePauli a b = 1 := by
  ext u v
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [sitePauli, pauliXZ, pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply,
      sum_zmod2, sgn, zval1, zoneone, zone_ne, zzero_ne] <;> ring_nf <;> simp
lemma tensorQ_mul {n : ℕ} (M N : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorQ M * tensorQ N = tensorQ (fun j => M j * N j) := by
  ext a b
  simp only [Matrix.mul_apply, tensorQ]
  rw [Fintype.prod_sum (fun j β => M j (a j) β * N j β (b j))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
theorem pauli_herm {m : ℕ} (x z : Bits m) : (pauli x z)ᴴ = pauli x z := by
  rw [pauli_eq_tensor, tensorQ_conjTranspose]; simp only [site_herm]
theorem pauli_sq {m : ℕ} (x z : Bits m) : pauli x z * pauli x z = 1 := by
  rw [pauli_eq_tensor, tensorQ_mul]; simp only [site_sq, tensorQ_one]
end TWaux
end QuantumOnePCA369.PauliPCA
namespace QuantumOnePCA369.PauliPCA.ATaux
open QuantumOnePCA369.PauliPCA
theorem shift_uniform {m : ℕ} {V : Type*} [AddCommMonoid V] (a : Bits m) (h : Bits m → V) :
    ∑ c : Bits m, h (a + c) = ∑ z : Bits m, h z :=
  Fintype.sum_equiv (Equiv.addLeft a) _ _ (fun _ => rfl)
theorem affine_twirl {m k : ℕ} (U : Matrix (Bits m) (Fin k) ℂ) :
    ∑ q : SymF2 m × Bits m, ∑ x : Bits m,
        (U.conjTranspose * pauli x (q.1.1.mulVec x + q.2) * U) *
          (U.conjTranspose * pauli x (q.1.1.mulVec x + q.2) * U)
      = ((Fintype.card (SymF2 m) : ℂ) * 2 ^ m * (U * U.conjTranspose).trace) •
          (U.conjTranspose * U) := by
  have inner : ∀ A : SymF2 m, ∑ c : Bits m, ∑ x : Bits m,
      (U.conjTranspose * pauli x (A.1.mulVec x + c) * U) *
        (U.conjTranspose * pauli x (A.1.mulVec x + c) * U)
        = ((2 : ℂ) ^ m * (U * U.conjTranspose).trace) • (U.conjTranspose * U) := by
    intro A
    rw [Finset.sum_comm]
    have hs : ∀ x : Bits m, ∑ c : Bits m,
        (U.conjTranspose * pauli x (A.1.mulVec x + c) * U) *
          (U.conjTranspose * pauli x (A.1.mulVec x + c) * U)
          = ∑ z : Bits m, (U.conjTranspose * pauli x z * U) * (U.conjTranspose * pauli x z * U) :=
      fun x => shift_uniform (A.1.mulVec x)
        (fun z => (U.conjTranspose * pauli x z * U) * (U.conjTranspose * pauli x z * U))
    simp only [hs]
    have e : ∀ x z : Bits m,
        (U.conjTranspose * pauli x z * U) * (U.conjTranspose * pauli x z * U) =
          U.conjTranspose * (pauli x z * (U * U.conjTranspose) * pauli x z) * U := by
      intro x z; simp only [Matrix.mul_assoc]
    simp only [e]
    have pull : ∀ X : Bits m → Bits m → Matrix (Bits m) (Bits m) ℂ,
        ∑ x, ∑ z, U.conjTranspose * X x z * U = U.conjTranspose * (∑ x, ∑ z, X x z) * U := by
      intro X
      simp only [Matrix.mul_sum, Matrix.sum_mul]
    rw [pull, TWaux.twirl, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  rw [Fintype.sum_prod_type]
  simp only [inner, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_assoc]
end QuantumOnePCA369.PauliPCA.ATaux
open QuantumOnePCA369.PauliPCA
theorem solution :
    ∀ {m k : ℕ} (U : Matrix (Bits m) (Fin k) ℂ), ∑ q : SymF2 m × Bits m, ∑ x : Bits m, (U.conjTranspose * pauli x (q.1.1.mulVec x + q.2) * U) * (U.conjTranspose * pauli x (q.1.1.mulVec x + q.2) * U) = ((Fintype.card (SymF2 m) : ℂ) * 2 ^ m * (U * U.conjTranspose).trace) • (U.conjTranspose * U) := by
  intro m k U
  exact QuantumOnePCA369.PauliPCA.ATaux.affine_twirl U
