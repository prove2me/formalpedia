-- Prove2me | solution 1 for CityMYCom.my_flip_binding
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:01:54.239048+00:00
-- url     : https://prove2.me/submissions/9cf5692e-c144-4fb9-a756-f04356178b3b

import Mathlib
import Definitions.hex_6a.hex_8f.Def_CityMYCom

namespace CityQCom

open scoped BigOperators Matrix ComplexOrder

/-! ### Basic library -/

section Basic

variable {ι : Type*} [Fintype ι]

/-- squared norm -/
noncomputable def nsq (u : ι → ℂ) : ℝ := ∑ i, Complex.normSq (u i)

/-- sesquilinear form of a matrix -/
def form (M : Matrix ι ι ℂ) (x y : ι → ℂ) : ℂ := star x ⬝ᵥ (M *ᵥ y)

lemma ip_eq_dot (u v : ι → ℂ) : ip u v = star u ⬝ᵥ v := rfl

lemma nsq_nonneg (u : ι → ℂ) : 0 ≤ nsq u :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _

lemma ip_self (u : ι → ℂ) : ip u u = (nsq u : ℂ) := by
  unfold ip nsq
  push_cast
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

lemma ip_conj (u v : ι → ℂ) : star (ip u v) = ip v u := by
  unfold ip
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

lemma ip_add_right (u v w : ι → ℂ) : ip u (v + w) = ip u v + ip u w := by
  simp [ip_eq_dot, dotProduct_add]

lemma ip_sub_right (u v w : ι → ℂ) : ip u (v - w) = ip u v - ip u w := by
  simp [ip_eq_dot, dotProduct_sub]

lemma ip_smul_right (u v : ι → ℂ) (c : ℂ) : ip u (c • v) = c * ip u v := by
  simp [ip_eq_dot, dotProduct_smul]

lemma ip_add_left (u v w : ι → ℂ) : ip (u + v) w = ip u w + ip v w := by
  simp [ip_eq_dot, add_dotProduct]

lemma ip_sub_left (u v w : ι → ℂ) : ip (u - v) w = ip u w - ip v w := by
  simp [ip_eq_dot, sub_dotProduct]

lemma ip_smul_left (u v : ι → ℂ) (c : ℂ) : ip (c • u) v = star c * ip u v := by
  simp [ip_eq_dot, smul_dotProduct, star_smul]

lemma form_one [DecidableEq ι] (x y : ι → ℂ) : form 1 x y = ip x y := by
  simp [form, ip_eq_dot]

lemma form_sub_mat [DecidableEq ι] (M N : Matrix ι ι ℂ) (x y : ι → ℂ) :
    form (M - N) x y = form M x y - form N x y := by
  simp [form, Matrix.sub_mulVec, dotProduct_sub]

lemma form_add_right (M : Matrix ι ι ℂ) (x y z : ι → ℂ) :
    form M x (y + z) = form M x y + form M x z := by
  simp [form, Matrix.mulVec_add, dotProduct_add]

lemma form_add_left (M : Matrix ι ι ℂ) (x y z : ι → ℂ) :
    form M (x + y) z = form M x z + form M y z := by
  simp [form, add_dotProduct]

lemma form_sub_right (M : Matrix ι ι ℂ) (x y z : ι → ℂ) :
    form M x (y - z) = form M x y - form M x z := by
  simp [form, Matrix.mulVec_sub, dotProduct_sub]

lemma form_sub_left (M : Matrix ι ι ℂ) (x y z : ι → ℂ) :
    form M (x - y) z = form M x z - form M y z := by
  simp [form, sub_dotProduct]

lemma form_smul_right (M : Matrix ι ι ℂ) (x y : ι → ℂ) (c : ℂ) :
    form M x (c • y) = c * form M x y := by
  simp [form, Matrix.mulVec_smul, dotProduct_smul]

lemma form_smul_left (M : Matrix ι ι ℂ) (x y : ι → ℂ) (c : ℂ) :
    form M (c • x) y = star c * form M x y := by
  simp [form, smul_dotProduct, star_smul]

lemma form_herm {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (x y : ι → ℂ) :
    form M y x = star (form M x y) := by
  unfold form
  rw [Matrix.star_dotProduct, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hM.eq]

lemma form_psd_nonneg {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (x : ι → ℂ) :
    0 ≤ form M x x := hM.dotProduct_mulVec_nonneg x

lemma re_of_nonneg {z : ℂ} (hz : 0 ≤ z) : (z.re : ℂ) = z := by
  have := Complex.nonneg_iff.mp hz
  apply Complex.ext <;> simp [this.2.symm]

lemma psd_cs {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (x y : ι → ℂ) :
    Complex.normSq (form M x y) ≤ (form M x x).re * (form M y y).re := by
  set X := form M x y with hX
  set a := (form M x x).re
  set d := (form M y y).re
  have key : ∀ s : ℝ, 0 ≤ (Complex.normSq X * d) * (s * s) + (-2 * Complex.normSq X) * s + a := by
    intro s
    have h0 := form_psd_nonneg hM (x - ((s : ℂ) * star X) • y)
    have h1 := (Complex.nonneg_iff.mp h0).1
    have hyx : form M y x = star X := form_herm hM.1 x y
    rw [form_sub_left, form_sub_right, form_sub_right, form_smul_left, form_smul_left,
      form_smul_right, form_smul_right, hyx, ← hX] at h1
    have hyy : form M y y = ((d : ℝ) : ℂ) := (re_of_nonneg (form_psd_nonneg hM y)).symm
    rw [hyy] at h1
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_conj,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.sub_im] at h1
    simp only [Complex.normSq_apply]
    nlinarith [h1]
  have hd := discrim_le_zero key
  unfold discrim at hd
  have hn := Complex.normSq_nonneg X
  have ha : 0 ≤ a := (Complex.nonneg_iff.mp (form_psd_nonneg hM x)).1
  have hd0 : 0 ≤ d := (Complex.nonneg_iff.mp (form_psd_nonneg hM y)).1
  rcases hn.lt_or_eq with h | h
  · nlinarith
  · rw [← h]; positivity

lemma ip_cs [DecidableEq ι] (u v : ι → ℂ) : Complex.normSq (ip u v) ≤ nsq u * nsq v := by
  have := psd_cs Matrix.PosSemidef.one u v
  simpa [form_one, ip_self] using this


lemma real_ineq (T a d X r : ℝ) (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hd0 : 0 ≤ d) (hd1 : d ≤ T) (hX0 : 0 ≤ X) (hXa : X ≤ a * d) (hXb : X ≤ (1 - a) * (T - d))
    (hr : r ^ 2 ≤ (1 - T) * X) : (d - T * a + 2 * r) ^ 2 ≤ T := by
  have hp : (d - T * a) ^ 2 + 4 * T * X ≤ T ^ 2 := by
    rcases le_total (T * a + d) T with h | h
    · have := mul_le_mul_of_nonneg_left hXa (by positivity : (0:ℝ) ≤ 4 * T)
      nlinarith [mul_nonneg hT0 ha0]
    · have := mul_le_mul_of_nonneg_left hXb (by positivity : (0:ℝ) ≤ 4 * T)
      nlinarith [mul_nonneg hT0 ha0, mul_le_mul_of_nonneg_left ha1 hT0]
  rcases hT0.lt_or_eq with hT | hT
  · rcases hT1.lt_or_eq with hT' | hT'
    · set p := d - T * a
      have h1 : 0 ≤ ((1 - T) * p - 2 * T * r) ^ 2 := sq_nonneg _
      have h2 : T * (1 - T) * (p + 2 * r) ^ 2 ≤ T * (1 - T) * T := by
        nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : (0:ℝ) ≤ 4 * T),
          mul_le_mul_of_nonneg_left hp (by linarith : (0:ℝ) ≤ 1 - T)]
      have hpos : 0 < T * (1 - T) := mul_pos hT (by linarith)
      exact le_of_mul_le_mul_left h2 hpos
    · subst hT'
      have : r = 0 := by nlinarith [sq_nonneg r]
      subst this
      nlinarith
  · subst hT
    have hd : d = 0 := le_antisymm hd1 hd0
    subst hd
    have : X = 0 := by nlinarith
    subst this
    have : r = 0 := by nlinarith [sq_nonneg r]
    subst this
    norm_num

lemma re_sq_le_normSq (z : ℂ) : z.re ^ 2 ≤ Complex.normSq z := by
  rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg z.im]

lemma form_re_eq {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (x : ι → ℂ) :
    form M x x = ((form M x x).re : ℂ) := (re_of_nonneg (form_psd_nonneg hM x)).symm

lemma effect_diff [DecidableEq ι] {E : Matrix ι ι ℂ} (hE : IsEffect E) {u v : ι → ℂ}
    (hu : nsq u = 1) (hv : nsq v = 1) :
    ((form E v v).re - (form E u u).re) ^ 2 ≤ 1 - Complex.normSq (ip u v) := by
  set c := ip u v with hc
  set w := v - c • u with hw
  have hv_eq : v = c • u + w := by simp [hw]
  have huu : ip u u = 1 := by rw [ip_self, hu]; simp
  have huw : ip u w = 0 := by rw [hw, ip_sub_right, ip_smul_right, huu, ← hc]; ring
  have hwu : ip w u = 0 := by rw [← ip_conj, huw, star_zero]
  set T := nsq w with hT
  have hvv : (nsq v : ℂ) = (Complex.normSq c : ℂ) + (T : ℂ) := by
    rw [← ip_self, ← ip_self, hv_eq, ip_add_left, ip_add_right, ip_add_right, ip_smul_left,
      ip_smul_left, ip_smul_right, ip_smul_right, huu, huw, hwu,
      Complex.normSq_eq_conj_mul_self, Complex.star_def]
    ring
  rw [hv] at hvv
  have hTc : T = 1 - Complex.normSq c := by
    have := congrArg Complex.re hvv
    simp at this
    linarith
  have hE1 := hE.1
  have hE2 := hE.2
  set a := (form E u u).re
  set d := (form E w w).re
  set x := form E u w
  have hwx : form E w u = star x := form_herm hE1.1 u w
  have hc1 : form E v v = star c * c * (a : ℂ) + (star c * x + star (star c * x)) + (d : ℂ) := by
    rw [hv_eq, form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
      form_smul_right, form_smul_right, hwx, form_re_eq hE1 u, form_re_eq hE1 w]
    simp only [star_mul', star_star, Complex.ofReal_re]
    ring
  have hvv' : (form E v v).re = Complex.normSq c * a + 2 * (star c * x).re + d := by
    rw [hc1]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have ha0 : 0 ≤ a := (Complex.nonneg_iff.mp (form_psd_nonneg hE1 u)).1
  have hd0 : 0 ≤ d := (Complex.nonneg_iff.mp (form_psd_nonneg hE1 w)).1
  have h1a : 0 ≤ 1 - a := by
    have := (Complex.nonneg_iff.mp (form_psd_nonneg hE2 u)).1
    rw [form_sub_mat, form_one, huu] at this
    simpa [a] using this
  have hTd : 0 ≤ T - d := by
    have := (Complex.nonneg_iff.mp (form_psd_nonneg hE2 w)).1
    rw [form_sub_mat, form_one, ip_self] at this
    simpa [d] using this
  have hXa : Complex.normSq x ≤ a * d := psd_cs hE1 u w
  have hXb : Complex.normSq x ≤ (1 - a) * (T - d) := by
    have := psd_cs hE2 u w
    rw [form_sub_mat, form_sub_mat, form_sub_mat, form_one, form_one, form_one, huw, huu,
      ip_self] at this
    simp only [zero_sub, Complex.normSq_neg, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re] at this
    exact this
  have hr : (star c * x).re ^ 2 ≤ (1 - T) * Complex.normSq x := by
    have := re_sq_le_normSq (star c * x)
    rw [Complex.normSq_mul, Complex.star_def, Complex.normSq_conj] at this
    rw [← Complex.star_def] at this
    rw [hTc]; linarith
  have hT0 : 0 ≤ T := nsq_nonneg w
  have hT1 : T ≤ 1 := by rw [hTc]; linarith [Complex.normSq_nonneg c]
  have key := real_ineq T a d (Complex.normSq x) (star c * x).re hT0 hT1 ha0 (by linarith)
    hd0 (by linarith) (Complex.normSq_nonneg x) hXa hXb hr
  rw [hvv']
  have : Complex.normSq c * a + 2 * (star c * x).re + d - a = d - T * a + 2 * (star c * x).re := by
    rw [hTc]; ring
  rw [this, hTc] at *
  linarith

end Basic

section Tensor

lemma ip_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : IsUnitaryOp U)
    (v w : ι → ℂ) : ip (U *ᵥ v) (U *ᵥ w) = ip v w := by
  have h : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  rw [ip_eq_dot, ip_eq_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    h, Matrix.one_mulVec]

lemma ip_tensor {α β : Type*} [Fintype α] [Fintype β] (f f' : α → ℂ) (g g' : β → ℂ) :
    ip (fun q : α × β => f q.1 * g q.2) (fun q => f' q.1 * g' q.2) = ip f f' * ip g g' := by
  unfold ip
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [star_mul']
  ring

variable {C Y : Type*} [Fintype C] [Fintype Y]

/-- slice of a vector on a product -/
def slice (x : C × Y → ℂ) (c : C) : Y → ℂ := fun y => x (c, y)

/-- gram matrix of slices -/
def gram (x : C × Y → ℂ) (c c' : C) : ℂ := ip (slice x c) (slice x c')

/-- `E ⊗ 1` -/
def kron1 [DecidableEq Y] (E : Matrix C C ℂ) : Matrix (C × Y) (C × Y) ℂ :=
  fun p p' => E p.1 p'.1 * (1 : Matrix Y Y ℂ) p.2 p'.2

lemma ip_self_gram (x : C × Y → ℂ) : ip x x = ∑ c, gram x c c := by
  unfold ip gram slice ip
  rw [Fintype.sum_prod_type]

lemma form_kron1_gram [DecidableEq Y] (E : Matrix C C ℂ) (x : C × Y → ℂ) :
    form (kron1 (Y := Y) E) x x = ∑ c, ∑ c', E c c' * gram x c c' := by
  simp only [form, dotProduct, Matrix.mulVec, kron1, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    gram, slice, ip, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma form_kron1_cols [DecidableEq Y] (E : Matrix C C ℂ) (x : C × Y → ℂ) :
    form (kron1 (Y := Y) E) x x = ∑ y, form E (fun c => x (c, y)) (fun c => x (c, y)) := by
  rw [form_kron1_gram]
  simp only [form, dotProduct, Matrix.mulVec, gram, slice, ip, Pi.star_apply, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun y _ => ?_
  ring

lemma kron1_herm [DecidableEq Y] {E : Matrix C C ℂ} (hE : E.IsHermitian) :
    (kron1 (Y := Y) E).IsHermitian := by
  ext p p'
  simp only [Matrix.conjTranspose_apply, kron1, star_mul', Matrix.one_apply]
  rw [← Matrix.conjTranspose_apply E, hE.eq]
  by_cases h : p.2 = p'.2
  · simp [h]
  · simp [h, Ne.symm h]

lemma kron1_psd [DecidableEq Y] {E : Matrix C C ℂ} (hE : E.PosSemidef) :
    (kron1 (Y := Y) E).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (kron1_herm hE.1) fun x => ?_
  show 0 ≤ form _ x x
  rw [form_kron1_cols]
  exact Finset.sum_nonneg fun y _ => form_psd_nonneg hE _

lemma one_sub_kron1 [DecidableEq C] [DecidableEq Y] (E : Matrix C C ℂ) :
    1 - kron1 (Y := Y) E = kron1 (1 - E) := by
  ext p p'
  simp only [Matrix.sub_apply, kron1, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : p.1 = p'.1 <;> by_cases h2 : p.2 = p'.2 <;> simp [h1, h2]

lemma kron1_effect [DecidableEq C] [DecidableEq Y] {E : Matrix C C ℂ} (hE : IsEffect E) :
    IsEffect (kron1 (Y := Y) E) := by
  refine ⟨kron1_psd hE.1, ?_⟩
  rw [one_sub_kron1]
  exact kron1_psd hE.2

lemma trace_rho {R : Type} [Fintype R] {C' : Type} [Fintype C'] (S : Commitment C' R)
    (E : Matrix C' C' ℂ) (b : Bool) :
    (E * S.rho b).trace = ∑ c, ∑ c', E c c' * gram (S.ψ b) c c' := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Commitment.rho, gram, slice, ip]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

end Tensor

section Bind

lemma nsq_eq_of_ip {ι : Type*} [Fintype ι] {u : ι → ℂ} {r : ℝ} (h : ip u u = (r : ℂ)) :
    nsq u = r := by
  rw [ip_self] at h; exact_mod_cast h

lemma ip_eq_of_nsq {ι : Type*} [Fintype ι] {u : ι → ℂ} {r : ℝ} (h : nsq u = r) :
    ip u u = (r : ℂ) := by
  rw [ip_self, h]

/-- normalisation: a unit vector `φ` with `nsq w ≤ |⟨φ, w⟩|²`, given some unit vector. -/
lemma exists_align {ι : Type*} [Fintype ι] (w τ : ι → ℂ) (hτ : nsq τ = 1) :
    ∃ φ : ι → ℂ, nsq φ = 1 ∧ nsq w ≤ Complex.normSq (ip φ w) := by
  by_cases hw : nsq w = 0
  · exact ⟨τ, hτ, by rw [hw]; exact Complex.normSq_nonneg _⟩
  · have hpos : 0 < nsq w := lt_of_le_of_ne (nsq_nonneg w) (Ne.symm hw)
    set k : ℝ := (Real.sqrt (nsq w))⁻¹ with hk
    have hsq : Real.sqrt (nsq w) ^ 2 = nsq w := Real.sq_sqrt hpos.le
    have hsqpos : 0 < Real.sqrt (nsq w) := Real.sqrt_pos.mpr hpos
    have hk2 : k * k * nsq w = 1 := by
      have : k * k = (nsq w)⁻¹ := by rw [hk, ← mul_inv, Real.mul_self_sqrt hpos.le]
      rw [this, inv_mul_cancel₀ hw]
    refine ⟨((k : ℝ) : ℂ) • w, ?_, ?_⟩
    · apply nsq_eq_of_ip
      rw [ip_smul_left, ip_smul_right, ip_self]
      simp only [Complex.star_def, Complex.conj_ofReal]
      rw [← hk2]; push_cast; ring
    · rw [ip_smul_left, ip_self]
      simp only [Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_mul, Complex.normSq_ofReal]
      have : k * nsq w * (k * nsq w) = (k * k * nsq w) * nsq w := by ring
      rw [this, hk2, one_mul]

variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq R]

/-- `ψ ⊗ φ` on `C × (R × Z)` -/
def tens {Z : Type} (ψ : C × R → ℂ) (φ : Z → ℂ) : C × (R × Z) → ℂ :=
  fun p => ψ (p.1, p.2.1) * φ p.2.2

lemma gram_attackState (A : BindAttack R) (hA : A.IsValid) (ψ : C × R → ℂ) (c c' : C) :
    gram (attackState A ψ) c c' = gram ψ c c' := by
  have h1 : slice (attackState A ψ) c = A.U *ᵥ (fun q => slice ψ c q.1 * A.τ q.2) := rfl
  have h2 : slice (attackState A ψ) c' = A.U *ᵥ (fun q => slice ψ c' q.1 * A.τ q.2) := rfl
  unfold gram
  rw [h1, h2, ip_unitary hA.2, ip_tensor, hA.1, mul_one]

lemma gram_tens {Z : Type} [Fintype Z] (ψ : C × R → ℂ) (φ : Z → ℂ) (c c' : C) :
    gram (tens ψ φ) c c' = gram ψ c c' * ip φ φ :=
  ip_tensor (slice ψ c) (slice ψ c') φ φ

lemma ip_tens_attack (S : Commitment C R) (A : BindAttack R) (φ : A.Z → ℂ) :
    ip (tens (S.ψ true) φ) (attackState A (S.ψ false)) = ip φ (bindVec S A) := by
  simp only [ip, tens, bindVec, Fintype.sum_prod_type, star_mul', Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z _ => ?_
  ring

lemma norm_sub_real (a b : ℝ) : ‖(a : ℂ) - (b : ℂ)‖ ^ 2 = (a - b) ^ 2 := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Bind

theorem thm_binding_hiding_tradeoff {C R : Type} [Fintype C] [DecidableEq C] [Fintype R]
    [DecidableEq R] (S : Commitment C R) (hS : S.IsValid) (A : BindAttack R) (hA : A.IsValid)
    (E : Matrix C C ℂ) (hE : IsEffect E) :
    bindAdv S A + hideAdv S E ^ 2 ≤ 1 := by
  have hτ : nsq A.τ = 1 := nsq_eq_of_ip (by rw [hA.1]; simp)
  obtain ⟨φ, hφ, hφw⟩ := exists_align (bindVec S A) A.τ hτ
  set χ := attackState A (S.ψ false) with hχdef
  set α := tens (S.ψ true) φ with hαdef
  have hχ : nsq χ = 1 := by
    apply nsq_eq_of_ip
    rw [ip_self_gram]
    simp only [hχdef, gram_attackState A hA]
    rw [← ip_self_gram, hS false]; simp
  have hα : nsq α = 1 := by
    apply nsq_eq_of_ip
    rw [ip_self_gram]
    simp only [hαdef, gram_tens, ip_eq_of_nsq hφ, Complex.ofReal_one, mul_one]
    rw [← ip_self_gram, hS true]
  have hE1 : IsEffect (kron1 (Y := R × A.Z) E) := kron1_effect hE
  have key := effect_diff hE1 hα hχ
  have htr0 : (E * S.rho false).trace = form (kron1 (Y := R × A.Z) E) χ χ := by
    rw [trace_rho, form_kron1_gram]
    simp only [hχdef, gram_attackState A hA]
  have htr1 : (E * S.rho true).trace = form (kron1 (Y := R × A.Z) E) α α := by
    rw [trace_rho, form_kron1_gram]
    simp only [hαdef, gram_tens, ip_eq_of_nsq hφ, Complex.ofReal_one, mul_one]
  have hhide : hideAdv S E ^ 2 = ((form (kron1 (Y := R × A.Z) E) χ χ).re -
      (form (kron1 (Y := R × A.Z) E) α α).re) ^ 2 := by
    unfold hideAdv
    rw [htr0, htr1, form_re_eq hE1.1 χ, form_re_eq hE1.1 α, norm_sub_real]
    simp only [Complex.ofReal_re]
  have hip : ip α χ = ip φ (bindVec S A) := ip_tens_attack S A φ
  rw [hhide]
  rw [hip] at key
  have : bindAdv S A = nsq (bindVec S A) := rfl
  linarith

section Compress

attribute [default_instance 150] Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

lemma star_ite' {p : Prop} [Decidable p] (a b : ℂ) :
    star (if p then a else b) = if p then star a else star b := by
  split_ifs <;> rfl

variable {C Z : Type} [Fintype C] [DecidableEq C] [Fintype Z] [DecidableEq Z]

/-- `(1 ⊗ ⟨τ|) M (1 ⊗ |τ⟩)` -/
def compress (τ : Z → ℂ) (M : Matrix (C × Z) (C × Z) ℂ) : Matrix C C ℂ :=
  fun x x' => ∑ z, ∑ z', star (τ z) * M (x, z) (x', z') * τ z'

/-- isometry `1 ⊗ |τ⟩` -/
def isoV (τ : Z → ℂ) : Matrix (C × Z) C ℂ := fun p c => (if p.1 = c then 1 else 0) * τ p.2

lemma compress_eq (τ : Z → ℂ) (M : Matrix (C × Z) (C × Z) ℂ) :
    compress τ M = (isoV (C := C) τ)ᴴ * M * isoV τ := by
  ext c c'
  simp only [compress, isoV, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    star_mul', star_ite', star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]

lemma isoV_iso (τ : Z → ℂ) (hτ : ip τ τ = 1) : (isoV (C := C) τ)ᴴ * isoV τ = 1 := by
  ext c c'
  simp only [isoV, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    star_mul', star_ite', star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Matrix.one_apply]
  by_cases h : c = c'
  · subst h; simp only [if_true]; rw [← hτ]; rfl
  · simp [h, Ne.symm h]

lemma compress_psd (τ : Z → ℂ) {M : Matrix (C × Z) (C × Z) ℂ} (hM : M.PosSemidef) :
    (compress τ M).PosSemidef := by
  rw [compress_eq]; exact hM.conjTranspose_mul_mul_same _

lemma compress_effect (τ : Z → ℂ) (hτ : ip τ τ = 1) {M : Matrix (C × Z) (C × Z) ℂ}
    (hM : IsEffect M) : IsEffect (compress τ M) := by
  refine ⟨compress_psd τ hM.1, ?_⟩
  have : 1 - compress τ M = compress τ (1 - M) := by
    rw [compress_eq, compress_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, isoV_iso τ hτ]
  rw [this]; exact compress_psd τ hM.2

lemma had_mat_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : IsUnitaryOp U)
    (ω : ℂ) (hω : ‖ω‖ = 1) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) :
    (1 + (σ * ω) • U)ᴴ * (1 + (σ * ω) • U) = (2 : ℂ) • (1 : Matrix ι ι ℂ) + (σ * ω) • U +
      star (σ * ω) • Uᴴ := by
  have h : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  have hω2 : star (σ * ω) * (σ * ω) = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_mul,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hω]
    rcases hσ with h | h <;> simp [h]
  have hω2' : (σ * ω) * star (σ * ω) = 1 := by rw [mul_comm]; exact hω2
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    add_mul, mul_add, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, h,
    smul_smul, hω2', one_smul, two_smul]
  abel

lemma had_effect_mat {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : IsUnitaryOp U) (ω : ℂ) (hω : ‖ω‖ = 1) :
    IsEffect (((1 : ℂ) / 4) • ((2 : ℂ) • (1 : Matrix ι ι ℂ) + ω • U + star ω • Uᴴ)) := by
  have h14 : (0 : ℂ) ≤ (1 : ℂ) / 4 := by
    rw [Complex.nonneg_iff]; norm_num
  constructor
  · have := had_mat_eq U hU ω hω 1 (Or.inl rfl)
    simp only [one_mul] at this
    rw [← this]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul h14
  · have := had_mat_eq U hU ω hω (-1) (Or.inr rfl)
    have e : (1 : Matrix ι ι ℂ) - ((1 : ℂ) / 4) • ((2 : ℂ) • (1 : Matrix ι ι ℂ) + ω • U +
        star ω • Uᴴ) = ((1 : ℂ) / 4) • ((2 : ℂ) • (1 : Matrix ι ι ℂ) + (-1 * ω) • U +
        star (-1 * ω) • Uᴴ) := by
      simp only [star_mul', star_neg, star_one, neg_mul, one_mul]
      module
    rw [e, ← this]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).smul h14

end Compress

section FlavorBinding

lemma isoV_mulVec {C Z : Type} [Fintype C] [DecidableEq C] (τ : Z → ℂ) (u : C → ℂ) :
    isoV (C := C) τ *ᵥ u = fun p => u p.1 * τ p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, isoV, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  ring

lemma form_compress {C Z : Type} [Fintype C] [DecidableEq C] [Fintype Z] [DecidableEq Z] (τ : Z → ℂ)
    (M : Matrix (C × Z) (C × Z) ℂ) (u v : C → ℂ) :
    form (compress τ M) u v = form M (fun p => u p.1 * τ p.2) (fun p => v p.1 * τ p.2) := by
  rw [compress_eq, form, form, ← isoV_mulVec, ← isoV_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]

lemma restoreAmp_eq {CT RT : Type} [Fintype CT] [Fintype RT] [DecidableEq RT]
    (T : Commitment CT RT) (A : BindAttack RT) :
    restoreAmp T A = ∑ c, form (compress A.τ A.U) (fun x => T.ψ true (c, x))
      (fun x => T.ψ false (c, x)) := by
  simp only [form_compress]
  have h : ∀ c x z, attackState A (T.ψ false) (c, (x, z)) =
      (A.U *ᵥ fun q => T.ψ false (c, q.1) * A.τ q.2) (x, z) := fun _ _ _ => rfl
  simp only [restoreAmp, bindVec, h, form, dotProduct, Fintype.sum_prod_type, Pi.star_apply,
    star_mul', Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  ring

variable {C R : Type} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]

lemma trace_rho_eq_form (S : Commitment C R) (K : Matrix C C ℂ) (b : Bool) :
    (K * S.rho b).trace = form (kron1 (Y := R) K) (S.ψ b) (S.ψ b) := by
  rw [trace_rho, form_kron1_gram]

lemma rho_herm (S : Commitment C R) (b : Bool) : (S.rho b).IsHermitian := by
  ext c c'
  simp only [Matrix.conjTranspose_apply, Commitment.rho, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

lemma trace_rho_one (S : Commitment C R) (hS : S.IsValid) (b : Bool) : (S.rho b).trace = 1 := by
  rw [← hS b]
  simp only [Matrix.trace, Matrix.diag, Commitment.rho, ip, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  ring

lemma trace_conjT_mul (S : Commitment C R) (K : Matrix C C ℂ) (b : Bool) :
    (Kᴴ * S.rho b).trace = star ((K * S.rho b).trace) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (rho_herm S b).eq,
    Matrix.trace_mul_comm]

lemma compress_add {Z : Type} [Fintype Z] [DecidableEq Z] (τ : Z → ℂ) (M N : Matrix (C × Z) (C × Z) ℂ) :
    compress τ (M + N) = compress τ M + compress τ N := by
  rw [compress_eq, compress_eq, compress_eq, Matrix.mul_add, Matrix.add_mul]

lemma compress_smul {Z : Type} [Fintype Z] [DecidableEq Z] (τ : Z → ℂ) (a : ℂ) (M : Matrix (C × Z) (C × Z) ℂ) :
    compress τ (a • M) = a • compress τ M := by
  rw [compress_eq, compress_eq, Matrix.mul_smul, Matrix.smul_mul]

lemma compress_conjT {Z : Type} [Fintype Z] [DecidableEq Z] (τ : Z → ℂ) (M : Matrix (C × Z) (C × Z) ℂ) :
    compress τ Mᴴ = (compress τ M)ᴴ := by
  rw [compress_eq, compress_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma compress_one {Z : Type} [Fintype Z] [DecidableEq Z] (τ : Z → ℂ) (hτ : ip τ τ = 1) :
    compress (C := C) τ 1 = 1 := by
  rw [compress_eq, Matrix.mul_one, isoV_iso τ hτ]

lemma trace_had (S : Commitment C R) (hS : S.IsValid) (A : BindAttack C) (hA : A.IsValid)
    (ω : ℂ) (b : Bool) :
    (hadEffect A ω * S.rho b).trace = (1 / 4) * (2 + ω * (compress A.τ A.U * S.rho b).trace +
      star ω * star ((compress A.τ A.U * S.rho b).trace)) := by
  have hh : hadEffect A ω = compress A.τ (((1 : ℂ) / 4) • ((2 : ℂ) • (1 : Matrix (C × A.Z) (C × A.Z) ℂ)
      + ω • A.U + star ω • A.Uᴴ)) := rfl
  rw [hh, compress_smul, compress_add, compress_add, compress_smul, compress_smul, compress_smul,
    compress_one _ hA.1, compress_conjT, Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    trace_rho_one S hS, trace_conjT_mul]
  simp only [smul_eq_mul, mul_one]

lemma flip_col_false (S : Commitment C R) (b : Bool) (ρ : R) :
    (fun x => (flip S).ψ b ((false, ρ), x)) =
      ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • (fun x => S.ψ false (x, ρ)) := by
  funext x
  simp only [flip, Bool.false_eq_true, if_false, Pi.smul_apply, smul_eq_mul]
  ring

lemma flip_col_true (S : Commitment C R) (b : Bool) (ρ : R) :
    (fun x => (flip S).ψ b ((true, ρ), x)) =
      ((if b then -1 else 1) / (Real.sqrt 2 : ℂ)) • (fun x => S.ψ true (x, ρ)) := by
  funext x
  simp only [flip, if_true, Pi.smul_apply, smul_eq_mul]
  ring

lemma restoreAmp_flip (S : Commitment C R) (A : BindAttack C) :
    restoreAmp (flip S) A = (1 / 2) * ((compress A.τ A.U * S.rho false).trace -
      (compress A.τ A.U * S.rho true).trace) := by
  rw [restoreAmp_eq, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [flip_col_false, flip_col_true, form_smul_left, form_smul_right, if_true,
    Bool.false_eq_true, if_false]
  rw [trace_rho_eq_form, trace_rho_eq_form, form_kron1_cols, form_kron1_cols,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hs : star ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = (1 : ℂ) / (Real.sqrt 2 : ℂ) := by
    simp [Complex.conj_ofReal]
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hs2; norm_num at hs2
  rw [star_div₀, star_neg, star_one, hs]
  simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
  field_simp
  rw [show ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 by rw [sq, hs2]]
  ring_nf
  rw [← Finset.sum_mul]
  ring

lemma re_add_star (z : ℂ) : z + star z = ((2 * z.re : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im] <;> ring

theorem thm_flavor_binding {C R : Type} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    (S : Commitment C R) (hS : S.IsValid) (A : BindAttack C) (hA : A.IsValid) :
    (∀ ω : ℂ, ‖ω‖ = 1 → IsEffect (hadEffect A ω)) ∧
      ‖restoreAmp (flip S) A‖ ≤ hideAdv S (hadEffect A 1) + hideAdv S (hadEffect A Complex.I) := by
  refine ⟨fun ω hω => compress_effect A.τ hA.1 (had_effect_mat A.U hA.2 ω hω), ?_⟩
  set Δ := (compress A.τ A.U * S.rho false).trace - (compress A.τ A.U * S.rho true).trace
  have hhide : ∀ ω : ℂ, hideAdv S (hadEffect A ω) = |(ω * Δ).re| / 2 := by
    intro ω
    unfold hideAdv
    rw [trace_had S hS A hA, trace_had S hS A hA]
    have : (1 / 4 : ℂ) * (2 + ω * (compress A.τ A.U * S.rho false).trace +
        star ω * star ((compress A.τ A.U * S.rho false).trace)) -
        (1 / 4) * (2 + ω * (compress A.τ A.U * S.rho true).trace +
        star ω * star ((compress A.τ A.U * S.rho true).trace)) =
        (1 / 4) * ((ω * Δ) + star (ω * Δ)) := by
      simp only [Δ, star_mul', star_sub]; ring
    rw [this, re_add_star, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    norm_num
    ring
  rw [hhide, hhide, restoreAmp_flip, norm_mul]
  have h1 := Complex.norm_le_abs_re_add_abs_im Δ
  simp only [one_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    abs_neg]
  norm_num
  linarith

end FlavorBinding

section FlavorHiding

/-- row reindexing of `bindOfDist` -/
def eF (R Z : Type) : R × (Bool × Z) ≃ (Bool × R) × Z where
  toFun a := ((!a.2.1, a.1), a.2.2)
  invFun b := (b.1.2, (!b.1.1, b.2))
  left_inv a := by simp
  right_inv b := by simp

/-- column reindexing of `bindOfDist` -/
def eG (R Z : Type) : R × (Bool × Z) ≃ (Bool × R) × Z where
  toFun a := ((a.2.1, a.1), a.2.2)
  invFun b := (b.1.2, (b.1.1, b.2))
  left_inv a := by simp
  right_inv b := by simp

variable {C R : Type} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]

lemma bindOfDist_U (D : UDist (Bool × R)) :
    (bindOfDist D).U = ((1 : Matrix ((Bool × R) × D.Z) ((Bool × R) × D.Z) ℂ) -
      (2 : ℂ) • (D.Wᴴ * D.P * D.W)).submatrix (eF R D.Z) (eG R D.Z) := rfl

lemma refl_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (W P : Matrix ι ι ℂ)
    (hW : IsUnitaryOp W) (hP : IsProjector P) :
    (1 - (2 : ℂ) • (Wᴴ * P * W))ᴴ * (1 - (2 : ℂ) • (Wᴴ * P * W)) = 1 := by
  have hWW : W * Wᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hW
    rwa [Matrix.star_eq_conjTranspose] at this
  have hMh : (Wᴴ * P * W)ᴴ = Wᴴ * P * W := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hP.1.eq, Matrix.mul_assoc]
  have hMM : (Wᴴ * P * W) * (Wᴴ * P * W) = Wᴴ * P * W := by
    calc (Wᴴ * P * W) * (Wᴴ * P * W) = Wᴴ * P * (W * Wᴴ) * P * W := by
          simp only [Matrix.mul_assoc]
      _ = Wᴴ * (P * P) * W := by rw [hWW, Matrix.mul_one, Matrix.mul_assoc (Wᴴ)]
      _ = Wᴴ * P * W := by rw [hP.2]
  set M := Wᴴ * P * W
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hMh]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, hMM, smul_smul]
  have : star (2 : ℂ) = 2 := by simp
  rw [this]
  module

lemma bindOfDist_valid (D : UDist (Bool × R)) (hD : D.IsValid) : (bindOfDist D).IsValid := by
  constructor
  · show ip (fun qz : Bool × D.Z => if qz.1 then 0 else D.τ qz.2)
      (fun qz : Bool × D.Z => if qz.1 then 0 else D.τ qz.2) = 1
    rw [← hD.1]
    simp [ip, Fintype.sum_prod_type]
  · have key : (((1 : Matrix ((Bool × R) × D.Z) ((Bool × R) × D.Z) ℂ) -
        (2 : ℂ) • (D.Wᴴ * D.P * D.W)).submatrix (eF R D.Z) (eG R D.Z))ᴴ *
        ((1 : Matrix ((Bool × R) × D.Z) ((Bool × R) × D.Z) ℂ) -
        (2 : ℂ) • (D.Wᴴ * D.P * D.W)).submatrix (eF R D.Z) (eG R D.Z) = 1 := by
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        refl_unitary D.W D.P hD.2.1 hD.2.2, Matrix.submatrix_one_equiv]
    rw [IsUnitaryOp, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, bindOfDist_U]
    exact key

/-- `|0⟩ ⊗ ψ₀(c,·) ⊗ τ` -/
def vecA (S : Commitment C R) (D : UDist (Bool × R)) (c : C) : (Bool × R) × D.Z → ℂ :=
  fun p => (if p.1.1 then 0 else S.ψ false (c, p.1.2)) * D.τ p.2

/-- `|1⟩ ⊗ ψ₁(c,·) ⊗ τ` -/
def vecB (S : Commitment C R) (D : UDist (Bool × R)) (c : C) : (Bool × R) × D.Z → ℂ :=
  fun p => (if p.1.1 then S.ψ true (c, p.1.2) else 0) * D.τ p.2

lemma flip_col_tens (S : Commitment C R) (D : UDist (Bool × R)) (b : Bool) (c : C) :
    (fun p : (Bool × R) × D.Z => (fun x => (flip S).ψ b (x, c)) p.1 * D.τ p.2) =
      ((1 : ℂ) / (Real.sqrt 2 : ℂ)) • (vecA S D c + (if b then (-1 : ℂ) else 1) • vecB S D c) := by
  funext p
  obtain ⟨⟨q, r⟩, z⟩ := p
  cases q <;> cases b <;> simp [flip, vecA, vecB] <;> ring

lemma hide_flip_eq (S : Commitment C R) (D : UDist (Bool × R)) (hD : D.IsValid) :
    (D.effect * (flip S).rho false).trace - (D.effect * (flip S).rho true).trace =
      (∑ c, form (D.Wᴴ * D.P * D.W) (vecB S D c) (vecA S D c)) +
        star (∑ c, form (D.Wᴴ * D.P * D.W) (vecB S D c) (vecA S D c)) := by
  have hE : D.effect = compress D.τ (D.Wᴴ * D.P * D.W) := rfl
  set M := D.Wᴴ * D.P * D.W with hM
  have hMh : M.IsHermitian := by
    show (D.Wᴴ * D.P * D.W)ᴴ = D.Wᴴ * D.P * D.W
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD.2.2.1.eq, Matrix.mul_assoc]
  rw [trace_rho_eq_form, trace_rho_eq_form, form_kron1_cols, form_kron1_cols,
    ← Finset.sum_sub_distrib, star_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hE, form_compress, form_compress, flip_col_tens, flip_col_tens]
  simp only [form_smul_left, form_smul_right, form_add_left, form_add_right, if_true,
    Bool.false_eq_true, if_false]
  have hG : form M (vecA S D c) (vecB S D c) = star (form M (vecB S D c) (vecA S D c)) :=
    form_herm hMh _ _
  have hk : star ((1 : ℂ) / (Real.sqrt 2 : ℂ)) * ((1 : ℂ) / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, one_mul, hs2]
  simp only [star_neg, star_one]
  rw [hG]
  linear_combination 2 * (form M (vecB S D c) (vecA S D c) +
    star (form M (vecB S D c) (vecA S D c))) * hk

lemma attack_bindOfDist (S : Commitment C R) (D : UDist (Bool × R)) (c : C) (r : R) (z : D.Z) :
    attackState (bindOfDist D) (S.ψ false) (c, (r, ((false, z) : Bool × D.Z))) =
      -2 * ((D.Wᴴ * D.P * D.W) *ᵥ vecA S D c) ((true, r), z) := by
  have h1 : attackState (bindOfDist D) (S.ψ false) (c, (r, ((false, z) : Bool × D.Z))) =
      ((((1 : Matrix ((Bool × R) × D.Z) ((Bool × R) × D.Z) ℂ) -
      (2 : ℂ) • (D.Wᴴ * D.P * D.W)).submatrix (eF R D.Z) (eG R D.Z)) *ᵥ
        (fun q : R × (Bool × D.Z) =>
        S.ψ false (c, q.1) * (if q.2.1 then 0 else D.τ q.2.2))) (r, (false, z)) := rfl
  have h2 : (fun q : R × (Bool × D.Z) => S.ψ false (c, q.1) * (if q.2.1 then 0 else D.τ q.2.2))
      ∘ (eG R D.Z).symm = vecA S D c := by
    funext p
    obtain ⟨⟨q, r'⟩, z'⟩ := p
    cases q <;> simp [eG, vecA]
  rw [h1, Matrix.submatrix_mulVec_equiv, h2]
  simp only [Function.comp_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have he : (eF R D.Z) (r, (false, z)) = ((true, r), z) := rfl
  rw [he]
  simp [vecA]

lemma bindVec_false (S : Commitment C R) (D : UDist (Bool × R)) (hD : D.IsValid) :
    ip D.τ (fun z => bindVec S (bindOfDist D) ((false, z) : Bool × D.Z)) =
      -2 * ∑ c, form (D.Wᴴ * D.P * D.W) (vecB S D c) (vecA S D c) := by
  simp only [bindVec, attack_bindOfDist]
  simp only [ip, form, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, vecB, if_true,
    Bool.false_eq_true, if_false, Pi.star_apply, star_mul', star_zero, zero_mul, Finset.sum_const_zero,
    add_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun z _ => ?_
  ring

lemma bindAdv_ge (S : Commitment C R) (D : UDist (Bool × R)) :
    nsq (fun z => bindVec S (bindOfDist D) ((false, z) : Bool × D.Z)) ≤ bindAdv S (bindOfDist D) := by
  show _ ≤ ∑ z : Bool × D.Z, Complex.normSq (bindVec S (bindOfDist D) z)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  unfold nsq
  linarith [Finset.sum_nonneg fun (z : D.Z) (_ : z ∈ Finset.univ) =>
    Complex.normSq_nonneg (bindVec S (bindOfDist D) ((true, z) : Bool × D.Z))]

theorem thm_flavor_hiding {C R : Type} [Fintype C] [DecidableEq C] [Fintype R] [DecidableEq R]
    (S : Commitment C R) (hS : S.IsValid) (D : UDist (Bool × R)) (hD : D.IsValid) :
    (bindOfDist D).IsValid ∧ hideAdv (flip S) D.effect ^ 2 ≤ bindAdv S (bindOfDist D) := by
  refine ⟨bindOfDist_valid D hD, ?_⟩
  set y := ∑ c, form (D.Wᴴ * D.P * D.W) (vecB S D c) (vecA S D c)
  have hh : hideAdv (flip S) D.effect = |2 * y.re| := by
    unfold hideAdv
    rw [hide_flip_eq S D hD, re_add_star, Complex.norm_real, Real.norm_eq_abs]
  have hτ : nsq D.τ = 1 := nsq_eq_of_ip (by rw [hD.1]; simp)
  have hcs := ip_cs D.τ (fun z => bindVec S (bindOfDist D) ((false, z) : Bool × D.Z))
  rw [bindVec_false S D hD, hτ, one_mul] at hcs
  have hge := bindAdv_ge S D
  rw [hh, sq_abs]
  have : Complex.normSq (-2 * y) = 4 * Complex.normSq y := by
    rw [Complex.normSq_mul]; norm_num [Complex.normSq_apply]
  have hre := re_sq_le_normSq y
  nlinarith

end FlavorHiding



end CityQCom

namespace CityMYCom

open scoped BigOperators Matrix ComplexOrder

section MY

variable {K : Type} [Fintype K] {d : ℕ}

lemma my_sqrt_inv_sq (n : ℕ) :
    star (((Real.sqrt n : ℂ))⁻¹) * ((Real.sqrt n : ℂ))⁻¹ = ((n : ℂ))⁻¹ := by
  have h : star (((Real.sqrt n : ℂ))⁻¹) = ((Real.sqrt n : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [h, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simp

lemma my_rho_false (G : CityPRS.StateGen K d) (c c' : Fin d) :
    (myCom G).rho false c c' = ((Fintype.card K : ℂ))⁻¹ * ∑ k, G.φ k c * star (G.φ k c') := by
  simp only [CityQCom.Commitment.rho, myCom, Fintype.sum_sum_type, Bool.false_eq_true,
    if_false, star_zero, mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul', ← my_sqrt_inv_sq]
  ring

lemma my_rho_true (G : CityPRS.StateGen K d) (c c' : Fin d) :
    (myCom G).rho true c c' = if c = c' then ((d : ℂ))⁻¹ else 0 := by
  simp only [CityQCom.Commitment.rho, myCom, Fintype.sum_sum_type, if_true,
    star_zero, mul_zero, Finset.sum_const_zero, zero_add]
  rw [← my_sqrt_inv_sq]
  by_cases h : c = c'
  · subst h
    rw [Finset.sum_eq_single c]
    · simp [mul_comm]
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : c = i
    · subst hi; simp [Ne.symm h]
    · simp [hi]

lemma my_ip_self_eq_trace (G : CityPRS.StateGen K d) (b : Bool) :
    CityQCom.ip ((myCom G).ψ b) ((myCom G).ψ b) = ((myCom G).rho b).trace := by
  simp only [Matrix.trace, Matrix.diag, CityQCom.Commitment.rho, CityQCom.ip,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  ring

lemma my_valid [Nonempty K] (hd : 0 < d) (G : CityPRS.StateGen K d) (hG : G.IsValid) :
    (myCom G).IsValid := by
  intro b
  unfold CityQCom.IsUnitVec
  rw [my_ip_self_eq_trace]
  cases b
  · simp only [Matrix.trace, Matrix.diag, my_rho_false, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ k, ∑ c, G.φ k c * star (G.φ k c) = 1 := by
      intro k
      rw [← hG k]
      unfold CityPRS.ip
      exact Finset.sum_congr rfl fun c _ => mul_comm _ _
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  · simp only [Matrix.trace, Matrix.diag, my_rho_true, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp

lemma sum_fin_one {β : Type*} [AddCommMonoid β] (g : (Fin 1 → Fin d) → β) :
    ∑ x, g x = ∑ i, g (fun _ => i) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun x => ?_
  congr 1
  funext j
  rw [Subsingleton.elim j 0]
  rfl

lemma tens_one (φ : Fin d → ℂ) (i : Fin d) : CityPRS.tens (t := 1) φ (fun _ => i) = φ i := by
  simp [CityPRS.tens]

lemma haar_one (hd : 0 < d) : CityPRS.haar 1 d = ((d : ℂ))⁻¹ • 1 := by
  have h1 : CityPRS.symProj 1 d = 1 := by
    unfold CityPRS.symProj
    rw [Fintype.sum_unique]
    ext x y
    simp [CityPRS.permOp, Matrix.one_apply]
  unfold CityPRS.haar
  rw [h1]
  simp

lemma ip_tens_lift (φ : Fin d → ℂ) (E : Matrix (Fin d) (Fin d) ℂ) :
    CityPRS.ip (CityPRS.tens (t := 1) φ) (liftOne E *ᵥ CityPRS.tens φ) =
      ∑ c, ∑ c', star (φ c) * E c c' * φ c' := by
  unfold CityPRS.ip
  rw [sum_fin_one (β := ℂ)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_one (β := ℂ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c' _ => ?_
  simp only [tens_one, liftOne]
  ring

lemma my_hide_eq [Nonempty K] (hd : 0 < d) (G : CityPRS.StateGen K d)
    (E : Matrix (Fin d) (Fin d) ℂ) :
    CityQCom.hideAdv (myCom G) E = CityPRS.prsAdv G 1 (liftOne E) := by
  unfold CityQCom.hideAdv CityPRS.prsAdv CityPRS.avg
  congr 2
  · simp only [ip_tens_lift, Matrix.trace, Matrix.diag, Matrix.mul_apply, my_rho_false]
    simp only [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  · rw [haar_one hd]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, my_rho_true, liftOne,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_zero, mul_one,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [sum_fin_one]

theorem sol_my_valid_hiding {K : Type} [Fintype K] [Nonempty K] {d : ℕ} (hd : 0 < d)
    (G : CityPRS.StateGen K d) (hG : G.IsValid) (E : Matrix (Fin d) (Fin d) ℂ) :
    (myCom G).IsValid ∧ CityQCom.hideAdv (myCom G) E = CityPRS.prsAdv G 1 (liftOne E) :=
  ⟨my_valid hd G hG, my_hide_eq hd G E⟩

lemma my_rho_true_eq (G : CityPRS.StateGen K d) :
    (myCom G).rho true = ((d : ℂ))⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext c c'
  rw [my_rho_true, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp

lemma my_rho_false_rank (G : CityPRS.StateGen K d) :
    ((myCom G).rho false).rank ≤ Fintype.card K := by
  set Φ : Matrix (Fin d) K ℂ := fun c k => G.φ k c
  have h : (myCom G).rho false = Φ * (((Fintype.card K : ℂ))⁻¹ • Φᴴ) := by
    ext c c'
    rw [my_rho_false, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [Matrix.conjTranspose_apply]
    ring
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem sol_my_binding {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] {d : ℕ} (hd : 0 < d)
    (G : CityPRS.StateGen K d) (hG : G.IsValid) (A : CityQCom.BindAttack (K ⊕ Fin d))
    (hA : A.IsValid) :
    CityQCom.bindAdv (myCom G) A ≤ 2 * (Fintype.card K : ℝ) / d := by
  have hS := my_valid hd G hG
  set ρ := (myCom G).rho false with hρdef
  have hρ : ρ.IsHermitian := CityQCom.rho_herm _ _
  set U : Matrix (Fin d) (Fin d) ℂ := (hρ.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  set f : Fin d → ℂ := fun i => if hρ.eigenvalues i = 0 then 0 else 1
  set Pj : Matrix (Fin d) (Fin d) ℂ := U * Matrix.diagonal f * Uᴴ
  have hUU : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  have hUU' : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hspec : ρ = U * Matrix.diagonal (RCLike.ofReal ∘ hρ.eigenvalues) * Uᴴ := by
    conv_lhs => rw [hρ.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  have hE : CityQCom.IsEffect Pj := by
    constructor
    · refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal ?_) U
      intro i; simp only [Pi.zero_apply, f]; split_ifs <;> norm_num
    · have : 1 - Pj = U * Matrix.diagonal (1 - f) * Uᴴ := by
        have hd1 : Matrix.diagonal (1 - f) = 1 - Matrix.diagonal f := by
          ext i j; by_cases h : i = j <;> simp [h, Matrix.diagonal_apply, Matrix.one_apply]
        rw [hd1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]
      rw [this]
      refine Matrix.PosSemidef.mul_mul_conjTranspose_same (Matrix.PosSemidef.diagonal ?_) U
      intro i; simp only [Pi.zero_apply, Pi.sub_apply, Pi.one_apply, f]; split_ifs <;> norm_num
  have hPjρ : Pj * ρ = ρ := by
    have : Matrix.diagonal f * Matrix.diagonal (RCLike.ofReal ∘ hρ.eigenvalues) =
        Matrix.diagonal (RCLike.ofReal ∘ hρ.eigenvalues) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      simp only [f, Function.comp_apply]
      split_ifs with h <;> simp [h]
    conv_lhs => rw [hspec]
    conv_rhs => rw [hspec]
    simp only [Pj, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU', Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal f),
      this]
  set r := Fintype.card {i // hρ.eigenvalues i ≠ 0}
  have hr : r ≤ Fintype.card K := by
    calc r = ρ.rank := hρ.rank_eq_card_non_zero_eigs.symm
      _ ≤ _ := my_rho_false_rank G
  have htrPj : Pj.trace = (r : ℂ) := by
    rw [Matrix.trace_mul_cycle, hUU', Matrix.one_mul, Matrix.trace_diagonal]
    simp only [f]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    exact (Fintype.card_subtype _).symm
  have hhide : CityQCom.hideAdv (myCom G) Pj = ‖((1 : ℝ) : ℂ) - (((r : ℝ) / d : ℝ) : ℂ)‖ := by
    unfold CityQCom.hideAdv
    rw [← hρdef, hPjρ, CityQCom.trace_rho_one _ hS, my_rho_true_eq, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_smul, htrPj]
    push_cast
    ring_nf
  have ht := CityQCom.thm_binding_hiding_tradeoff (myCom G) hS A hA Pj hE
  rw [hhide, CityQCom.norm_sub_real] at ht
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hrK : (r : ℝ) ≤ Fintype.card K := by exact_mod_cast hr
  have : (r : ℝ) / d ≤ (Fintype.card K : ℝ) / d := div_le_div_of_nonneg_right hrK hdpos.le
  have h2 : 2 * (Fintype.card K : ℝ) / d = 2 * ((Fintype.card K : ℝ) / d) := by ring
  rw [h2]
  nlinarith [sq_nonneg ((r : ℝ) / d)]

theorem sol_my_flip_hiding {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] {d : ℕ} (hd : 0 < d)
    (G : CityPRS.StateGen K d) (hG : G.IsValid) (D : CityQCom.UDist (Bool × (K ⊕ Fin d)))
    (hD : D.IsValid) :
    CityQCom.hideAdv (CityQCom.flip (myCom G)) D.effect ≤
      Real.sqrt (2 * (Fintype.card K : ℝ) / d) := by
  obtain ⟨hv, h⟩ := CityQCom.thm_flavor_hiding (myCom G) (my_valid hd G hG) D hD
  have hb := sol_my_binding hd G hG _ hv
  have h0 : 0 ≤ CityQCom.hideAdv (CityQCom.flip (myCom G)) D.effect := norm_nonneg _
  exact Real.le_sqrt_of_sq_le (h.trans hb)

theorem sol_my_flip_binding {K : Type} [Fintype K] [Nonempty K] {d : ℕ} (hd : 0 < d)
    (G : CityPRS.StateGen K d) (hG : G.IsValid) (A : CityQCom.BindAttack (Fin d))
    (hA : A.IsValid) :
    ‖CityQCom.restoreAmp (CityQCom.flip (myCom G)) A‖ ≤
      CityPRS.prsAdv G 1 (liftOne (CityQCom.hadEffect A 1)) +
        CityPRS.prsAdv G 1 (liftOne (CityQCom.hadEffect A Complex.I)) := by
  classical
  have h := (CityQCom.thm_flavor_binding (myCom G) (my_valid hd G hG) A hA).2
  rwa [my_hide_eq hd G, my_hide_eq hd G] at h

end MY

end CityMYCom


open scoped BigOperators Matrix ComplexOrder

open CityMYCom CityQCom CityPRS in
theorem solution {K : Type} [Fintype K] [Nonempty K] {d : ℕ} (hd : 0 < d)
    (G : StateGen K d) (hG : G.IsValid) (A : BindAttack (Fin d)) (hA : A.IsValid) :
    ‖restoreAmp (flip (myCom G)) A‖ ≤
      prsAdv G 1 (liftOne (hadEffect A 1)) + prsAdv G 1 (liftOne (hadEffect A Complex.I)) :=
  sol_my_flip_binding hd G hG A hA
