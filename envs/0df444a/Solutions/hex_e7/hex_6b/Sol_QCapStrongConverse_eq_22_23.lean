-- Prove2me | solution 1 for QCapStrongConverse.eq_22_23
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:49:27.628061+00:00
-- url     : https://prove2.me/submissions/458b91d1-d814-4831-80f4-fc39ab82b5fb

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels
import Definitions.hex_5d.hex_d2.Def_QCapStrongConverse_Codes

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix Filter
open scoped ComplexOrder Kronecker Topology

namespace QCapStrongConverse
namespace E22

section Entries

variable {X Y Ev R P : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Ev] [DecidableEq Ev] [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]

lemma one_kron_apply {P Q : Type*} (K : Matrix P Q ℂ) (r r' : R) (p : P) (q : Q) :
    ((1 : Matrix R R ℂ) ⊗ₖ K) (r, p) (r', q) = if r = r' then K p q else 0 := by
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- entries of `(1 ⊗ V) ρ (1 ⊗ V)†` -/
lemma conj_apply (V : Matrix P X ℂ) (ρ : Matrix (R × X) (R × X) ℂ) (r r' : R) (a a' : P) :
    (((1 : Matrix R R ℂ) ⊗ₖ V) * ρ * ((1 : Matrix R R ℂ) ⊗ₖ V)ᴴ) (r, a) (r', a') =
      ∑ x, ∑ x', V a x * ρ (r, x) (r', x') * star (V a' x') := by
  have h1 : ∀ s2 x', (((1 : Matrix R R ℂ) ⊗ₖ V) * ρ) (r, a) (s2, x') =
      ∑ x, V a x * ρ (r, x) (s2, x') := by
    intro s2 x'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · simp [one_kron_apply]
    · intro b _ hb
      simp [one_kron_apply, Ne.symm hb]
    · simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r']
  · simp only [h1, Matrix.conjTranspose_apply, one_kron_apply, if_pos rfl, Finset.sum_mul,
      if_true, ite_true, eq_self_iff_true]
    rw [Finset.sum_comm]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro x' _
    simp [Matrix.conjTranspose_apply, one_kron_apply, Ne.symm hb]
  · simp

lemma chanRef_apply (V : Matrix (Y × Ev) X ℂ) (ρ : Matrix (R × X) (R × X) ℂ) (r r' : R) (y y' : Y) :
    chanRef V ρ (r, y) (r', y') =
      ∑ e, ∑ x, ∑ x', V (y, e) x * ρ (r, x) (r', x') * star (V (y', e) x') := by
  simp only [chanRef, ptraceThird, ptraceRight, assoc3, Matrix.reindex_apply,
    Matrix.submatrix_apply, stineOutRef]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  exact conj_apply V ρ r r' (y, e) (y', e)

lemma applyRight_apply {M : ℕ} (D : KrausChannel Y (Fin M)) (Z : Matrix (R × Y) (R × Y) ℂ)
    (r r' : R) (b b' : Fin M) :
    D.applyRight Z (r, b) (r', b') =
      ∑ l, ∑ y, ∑ y', D.K l b y * Z (r, y) (r', y') * star (D.K l b' y') := by
  simp only [KrausChannel.applyRight, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  exact conj_apply (D.K l) Z r r' b b'

lemma trace_maxEnt_mul {M : ℕ} (Z : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) :
    Matrix.trace (maxEnt M * Z) = (1 / (M : ℂ)) * ∑ i, ∑ j, Z (j, j) (i, i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, maxEnt, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single i]
  · simp only [true_and, if_true]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro j' _
    simp [Ne.symm hb]
  · simp

end Entries

section Formula

variable {X Y Ev : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Ev] [DecidableEq Ev]

/-- the vectors of the fidelity formula -/
def uu {M : ℕ} (D : KrausChannel Y (Fin M)) (V : Matrix (Y × Ev) X ℂ) (l : Fin D.k) (e : Ev)
    (p : Fin M × X) : ℂ :=
  ∑ y, D.K l p.1 y * V (y, e) p.2

lemma eg_formula {M : ℕ} (V : Matrix (Y × Ev) X ℂ) (ρ : Matrix (Fin M × X) (Fin M × X) ℂ)
    (D : KrausChannel Y (Fin M)) :
    Matrix.trace (maxEnt M * D.applyRight (chanRef V ρ)) =
      (1 / (M : ℂ)) * ∑ l, ∑ e, ∑ p, ∑ q, uu D V l e p * ρ p q * star (uu D V l e q) := by
  rw [trace_maxEnt_mul]
  congr 1
  simp only [applyRight_apply, chanRef_apply, uu, Finset.mul_sum, Finset.sum_mul, star_sum,
    Fintype.sum_prod_type]
  let σ : (Fin M × Fin M × Fin D.k × Y × Y × Ev × X × X) ≃
      (Fin D.k × Ev × Fin M × X × Fin M × X × Y × Y) :=
    { toFun := fun t => (t.2.2.1, t.2.2.2.2.2.1, t.2.1, t.2.2.2.2.2.2.1, t.1, t.2.2.2.2.2.2.2,
        t.2.2.2.2.1, t.2.2.2.1)
      invFun := fun t => (t.2.2.2.2.1, t.2.2.1, t.1, t.2.2.2.2.2.2.2, t.2.2.2.2.2.2.1, t.2.1,
        t.2.2.2.1, t.2.2.2.2.2.1)
      left_inv := fun t => rfl
      right_inv := fun t => rfl }
  have key := Fintype.sum_equiv σ
    (fun t : (Fin M × Fin M × Fin D.k × Y × Y × Ev × X × X) =>
      D.K t.2.2.1 t.2.1 t.2.2.2.1 * (V (t.2.2.2.1, t.2.2.2.2.2.1) t.2.2.2.2.2.2.1 *
        ρ (t.2.1, t.2.2.2.2.2.2.1) (t.1, t.2.2.2.2.2.2.2) *
        star (V (t.2.2.2.2.1, t.2.2.2.2.2.1) t.2.2.2.2.2.2.2)) * star (D.K t.2.2.1 t.1 t.2.2.2.2.1))
    (fun t : (Fin D.k × Ev × Fin M × X × Fin M × X × Y × Y) =>
      D.K t.1 t.2.2.1 t.2.2.2.2.2.2.2 * V (t.2.2.2.2.2.2.2, t.2.1) t.2.2.2.1 *
        ρ (t.2.2.1, t.2.2.2.1) (t.2.2.2.2.1, t.2.2.2.2.2.1) *
        star (D.K t.1 t.2.2.2.2.1 t.2.2.2.2.2.2.1 * V (t.2.2.2.2.2.2.1, t.2.1) t.2.2.2.2.2.1))
    (fun t => by simp only [σ, Equiv.coe_fn_mk, star_mul']; ring)
  simp only [Fintype.sum_prod_type] at key
  rw [key]

end Formula

section Split

/-- `X^{n+m} ≃ X^n × X^m` -/
def splitE (n m : ℕ) (X : Type*) : (Fin (n + m) → X) ≃ (Fin n → X) × (Fin m → X) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl X)).trans (Equiv.sumArrowEquivProdArrow _ _ X)

lemma splitE_apply (n m : ℕ) {X : Type*} (x : Fin (n + m) → X) :
    splitE n m X x = (fun i => x (Fin.castAdd m i), fun j => x (Fin.natAdd n j)) := by
  ext i <;> simp [splitE, Equiv.arrowCongr_apply, Equiv.sumArrowEquivProdArrow_apply_fst,
    Equiv.sumArrowEquivProdArrow_apply_snd]

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

lemma tensorPow_add (U : Matrix (B × E) A ℂ) (n m : ℕ) (y : Fin (n + m) → B)
    (e : Fin (n + m) → E) (x : Fin (n + m) → A) :
    tensorPow U (n + m) (y, e) x =
      tensorPow U n ((splitE n m B y).1, (splitE n m E e).1) (splitE n m A x).1 *
        tensorPow U m ((splitE n m B y).2, (splitE n m E e).2) (splitE n m A x).2 := by
  simp only [tensorPow, splitE_apply]
  rw [Fin.prod_univ_add]

end Split

section Basic

variable {X Y Ev R P Q : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Ev] [DecidableEq Ev] [Fintype R] [DecidableEq R] [Fintype P] [DecidableEq P]
  [Fintype Q] [DecidableEq Q]

lemma proj_psd (Pm : Matrix P P ℂ) (hH : Pmᴴ = Pm) (hI : Pm * Pm = Pm) : Pm.PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self Pm
  rwa [hH, hI] at this

lemma proj_compl_psd (Pm : Matrix P P ℂ) (hH : Pmᴴ = Pm) (hI : Pm * Pm = Pm) :
    (1 - Pm).PosSemidef := by
  apply proj_psd
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hI]
    abel

lemma trace_mul_psd_nonneg (Mm Xm : Matrix P P ℂ) (hM : Mm.PosSemidef) (hX : Xm.PosSemidef) :
    0 ≤ (Mm * Xm).trace.re := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_nonneg
  intro k _
  have h := hM.dotProduct_mulVec_nonneg (v k)
  have h2 : (Mm * vecMulVec (v k) (star (v k))).trace = star (v k) ⬝ᵥ (Mm *ᵥ v k) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  rw [h2]
  exact (Complex.nonneg_iff.mp h).1

/-- trace of a product of Hermitian matrices is real -/
lemma trace_mul_herm_im (Mm Xm : Matrix P P ℂ) (hM : Mmᴴ = Mm) (hX : Xmᴴ = Xm) :
    (Mm * Xm).trace.im = 0 := by
  have h : star ((Mm * Xm).trace) = (Mm * Xm).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM, hX, Matrix.trace_mul_comm]
  have := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

/-- the slice `V_e` of a Stinespring matrix -/
def slice (V : Matrix (Y × Ev) X ℂ) (e : Ev) : Matrix Y X ℂ := Matrix.of fun y x => V (y, e) x

lemma chanRef_eq_sum (V : Matrix (Y × Ev) X ℂ) (ρ : Matrix (R × X) (R × X) ℂ) :
    chanRef V ρ = ∑ e, ((1 : Matrix R R ℂ) ⊗ₖ slice V e) * ρ *
      ((1 : Matrix R R ℂ) ⊗ₖ slice V e)ᴴ := by
  ext ⟨r, y⟩ ⟨r', y'⟩
  rw [chanRef_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [conj_apply]
  rfl

lemma chanRef_psd (V : Matrix (Y × Ev) X ℂ) (ρ : Matrix (R × X) (R × X) ℂ)
    (hρ : ρ.PosSemidef) : (chanRef V ρ).PosSemidef := by
  rw [chanRef_eq_sum]
  exact Matrix.posSemidef_sum _ (fun e _ => hρ.mul_mul_conjTranspose_same _)

lemma applyRight_psd {Z : Type*} [Fintype Z] (D : KrausChannel Y Z)
    (Zm : Matrix (R × Y) (R × Y) ℂ) (hZ : Zm.PosSemidef) : (D.applyRight Zm).PosSemidef :=
  Matrix.posSemidef_sum _ (fun l _ => hZ.mul_mul_conjTranspose_same _)

lemma one_kron_sum {ι : Type*} (s : Finset ι) (W : ι → Matrix P Q ℂ) :
    ∑ i ∈ s, ((1 : Matrix R R ℂ) ⊗ₖ W i) = (1 : Matrix R R ℂ) ⊗ₖ ∑ i ∈ s, W i := by
  ext ⟨r, p⟩ ⟨r', q⟩
  simp only [Matrix.sum_apply, one_kron_apply]
  split_ifs <;> simp

lemma trace_conj_sum {ι : Type*} [Fintype ι] (W : ι → Matrix P Q ℂ)
    (hW : ∑ i, (W i)ᴴ * W i = 1) (Zm : Matrix (R × Q) (R × Q) ℂ) :
    Matrix.trace (∑ i, ((1 : Matrix R R ℂ) ⊗ₖ W i) * Zm * ((1 : Matrix R R ℂ) ⊗ₖ W i)ᴴ) =
      Matrix.trace Zm := by
  rw [Matrix.trace_sum]
  have h1 : ∀ i, Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ W i) * Zm * ((1 : Matrix R R ℂ) ⊗ₖ W i)ᴴ) =
      Matrix.trace (((1 : Matrix R R ℂ) ⊗ₖ ((W i)ᴴ * W i)) * Zm) := by
    intro i
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  simp only [h1]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, one_kron_sum, hW, Matrix.one_kronecker_one,
    Matrix.one_mul]

lemma trace_applyRight {Z : Type*} [Fintype Z] [DecidableEq Z] (D : KrausChannel Y Z)
    (Zm : Matrix (R × Y) (R × Y) ℂ) : Matrix.trace (D.applyRight Zm) = Matrix.trace Zm :=
  trace_conj_sum D.K D.tp Zm

lemma slice_sum (V : Matrix (Y × Ev) X ℂ) (hV : Vᴴ * V = 1) :
    ∑ e, (slice V e)ᴴ * slice V e = 1 := by
  ext x x'
  have h := congrFun (congrFun hV x) x'
  rw [Matrix.mul_apply, Fintype.sum_prod_type] at h
  rw [Matrix.sum_apply, ← h, Finset.sum_comm]
  rfl

lemma trace_chanRef (V : Matrix (Y × Ev) X ℂ) (hV : Vᴴ * V = 1) (ρ : Matrix (R × X) (R × X) ℂ) :
    Matrix.trace (chanRef V ρ) = Matrix.trace ρ := by
  rw [chanRef_eq_sum]
  exact trace_conj_sum (slice V) (slice_sum V hV) ρ

end Basic

section Basic2

variable {X Y Ev : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Ev] [DecidableEq Ev]

lemma chan_eq_sum (V : Matrix (Y × Ev) X ℂ) (ρ : Matrix X X ℂ) :
    chan V ρ = ∑ e, slice V e * ρ * (slice V e)ᴴ := by
  ext y y'
  simp only [chan, ptraceRight, stineOut, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, slice, Matrix.of_apply]

lemma chan_psd (V : Matrix (Y × Ev) X ℂ) (ρ : Matrix X X ℂ) (hρ : ρ.PosSemidef) :
    (chan V ρ).PosSemidef := by
  rw [chan_eq_sum]
  exact Matrix.posSemidef_sum _ (fun e _ => hρ.mul_mul_conjTranspose_same _)

lemma trace_chan (V : Matrix (Y × Ev) X ℂ) (hV : Vᴴ * V = 1) (ρ : Matrix X X ℂ) :
    Matrix.trace (chan V ρ) = Matrix.trace ρ := by
  rw [chan_eq_sum, Matrix.trace_sum]
  have h1 : ∀ e, Matrix.trace (slice V e * ρ * (slice V e)ᴴ) =
      Matrix.trace ((slice V e)ᴴ * slice V e * ρ) := by
    intro e
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [h1]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, slice_sum V hV, Matrix.one_mul]

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

lemma tensorPow_iso (U : Matrix (B × E) A ℂ) (hU : Uᴴ * U = 1) (n : ℕ) :
    (tensorPow U n)ᴴ * tensorPow U n = 1 := by
  ext x x'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorPow]
  have h1 : ∀ p : (Fin n → B) × (Fin n → E), star (∏ i, U (p.1 i, p.2 i) (x i)) *
      ∏ i, U (p.1 i, p.2 i) (x' i) = ∏ i, (star (U (p.1 i, p.2 i) (x i)) * U (p.1 i, p.2 i) (x' i)) := by
    intro p
    rw [Finset.prod_mul_distrib, star_prod]
  simp only [h1]
  have h2 : ∑ p : (Fin n → B) × (Fin n → E), ∏ i, (star (U (p.1 i, p.2 i) (x i)) *
      U (p.1 i, p.2 i) (x' i)) = ∑ g : Fin n → B × E, ∏ i, (star (U (g i) (x i)) * U (g i) (x' i)) := by
    exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => B) (fun _ => E)).symm
      _ _ (fun p => rfl))
  rw [h2, ← Fintype.prod_sum (fun i (c : B × E) => star (U c (x i)) * U c (x' i))]
  have h3 : ∀ i, ∑ c : B × E, star (U c (x i)) * U c (x' i) = if x i = x' i then 1 else 0 := by
    intro i
    have := congrFun (congrFun hU (x i)) (x' i)
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.conjTranspose_apply] using this
  simp only [h3, Matrix.one_apply]
  by_cases hx : x = x'
  · subst hx
    simp
  · rw [if_neg hx]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ x' i := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi])

lemma maxEnt_herm (M : ℕ) : (maxEnt M)ᴴ = maxEnt M := by
  ext p q
  simp only [Matrix.conjTranspose_apply, maxEnt]
  by_cases h1 : q.1 = q.2 ∧ p.1 = p.2
  · rw [if_pos h1, if_pos ⟨h1.2, h1.1⟩]
    simp
  · rw [if_neg h1, if_neg (fun h => h1 ⟨h.2, h.1⟩)]
    simp

lemma maxEnt_idem (M : ℕ) (hM : 1 ≤ M) : maxEnt M * maxEnt M = maxEnt M := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  ext p q
  simp only [Matrix.mul_apply, maxEnt, Fintype.sum_prod_type]
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2
  · simp only [hp, hq, true_and, and_true, if_true]
    have : ∀ a : Fin M, ∑ b : Fin M, (if a = b then 1 / (M : ℂ) else 0) *
        (if a = b then 1 / (M : ℂ) else 0) = 1 / (M : ℂ) * (1 / M) := by
      intro a
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp [hq]
  · simp [hp]
  · simp [hp]

lemma maxEnt_trace_le (M : ℕ) (hM : 1 ≤ M) (Z : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hZ : Z.PosSemidef) : (Matrix.trace (maxEnt M * Z)).re ≤ (Matrix.trace Z).re := by
  have h := trace_mul_psd_nonneg _ _ (proj_compl_psd _ (maxEnt_herm M) (maxEnt_idem M hM)) hZ
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at h
  linarith

end Basic2

section SumProd

lemma sum_sum_prod {α1 α2 β1 β2 : Type*} [Fintype α1] [Fintype α2] [Fintype β1] [Fintype β2]
    (f1 : α1 → β1 → ℂ) (f2 : α2 → β2 → ℂ) :
    ∑ a : α1 × α2, ∑ b : β1 × β2, f1 a.1 b.1 * f2 a.2 b.2 =
      (∑ a1, ∑ b1, f1 a1 b1) * (∑ a2, ∑ b2, f2 a2 b2) := by
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => ?_))
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma sum_sum_sum_prod {α1 α2 β1 β2 γ1 γ2 : Type*} [Fintype α1] [Fintype α2] [Fintype β1]
    [Fintype β2] [Fintype γ1] [Fintype γ2]
    (f1 : α1 → β1 → γ1 → ℂ) (f2 : α2 → β2 → γ2 → ℂ) :
    ∑ a : α1 × α2, ∑ b : β1 × β2, ∑ c : γ1 × γ2, f1 a.1 b.1 c.1 * f2 a.2 b.2 c.2 =
      (∑ a1, ∑ b1, ∑ c1, f1 a1 b1 c1) * (∑ a2, ∑ b2, ∑ c2, f2 a2 b2 c2) := by
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun a2 _ => ?_))
  exact sum_sum_prod (f1 a1) (f2 a2)

end SumProd

section ProdEg

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

lemma sum_sum_equiv {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (e1 : α ≃ γ) (e2 : β ≃ δ) (F : γ → δ → ℂ) :
    ∑ a, ∑ b, F (e1 a) (e2 b) = ∑ c, ∑ d, F c d := by
  rw [← Fintype.sum_equiv e1 (fun a => ∑ b, F (e1 a) (e2 b)) (fun c => ∑ d, F c d)]
  intro a
  exact Fintype.sum_equiv e2 _ _ (fun b => rfl)

lemma trace_submatrix_equiv' {α β : Type*} [Fintype α] [Fintype β] (Xm : Matrix β β ℂ)
    (e : α ≃ β) : Matrix.trace (Xm.submatrix e e) = Matrix.trace Xm := by
  unfold Matrix.trace
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

variable (n m M1 M2 : ℕ)

def eRA : Fin (M1 * M2) × (Fin (n + m) → A) ≃ (Fin M1 × (Fin n → A)) × (Fin M2 × (Fin m → A)) :=
  (Equiv.prodCongr finProdFinEquiv.symm (splitE n m A)).trans (Equiv.prodProdProdComm _ _ _ _)

lemma eRA_apply (p : Fin (M1 * M2) × (Fin (n + m) → A)) :
    eRA n m M1 M2 p = (((finProdFinEquiv.symm p.1).1, (splitE n m A p.2).1),
      ((finProdFinEquiv.symm p.1).2, (splitE n m A p.2).2)) := rfl

def prodRho (ρ1 : Matrix (Fin M1 × (Fin n → A)) (Fin M1 × (Fin n → A)) ℂ)
    (ρ2 : Matrix (Fin M2 × (Fin m → A)) (Fin M2 × (Fin m → A)) ℂ) :
    Matrix (Fin (M1 * M2) × (Fin (n + m) → A)) (Fin (M1 * M2) × (Fin (n + m) → A)) ℂ :=
  (ρ1 ⊗ₖ ρ2).submatrix (eRA n m M1 M2) (eRA n m M1 M2)

lemma prodRho_density (ρ1 : Matrix (Fin M1 × (Fin n → A)) (Fin M1 × (Fin n → A)) ℂ)
    (ρ2 : Matrix (Fin M2 × (Fin m → A)) (Fin M2 × (Fin m → A)) ℂ)
    (h1 : IsDensity ρ1) (h2 : IsDensity ρ2) : IsDensity (prodRho n m M1 M2 ρ1 ρ2) := by
  refine ⟨(h1.1.kronecker h2.1).submatrix _, ?_⟩
  rw [prodRho, trace_submatrix_equiv', Matrix.trace_kronecker, h1.2, h2.2, one_mul]

lemma kron_sum_sum {ι κ P1 Q1 P2 Q2 S T : Type*} [Fintype ι] [Fintype κ]
    (Am : ι → Matrix P1 Q1 ℂ) (Bm : κ → Matrix P2 Q2 ℂ) (f : S → P1 × P2) (g : T → Q1 × Q2) :
    ∑ i, ∑ j, (Am i ⊗ₖ Bm j).submatrix f g = ((∑ i, Am i) ⊗ₖ (∑ j, Bm j)).submatrix f g := by
  ext s t
  simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul_sum]

def prodKraus (D1 : KrausChannel (Fin n → B) (Fin M1)) (D2 : KrausChannel (Fin m → B) (Fin M2)) :
    KrausChannel (Fin (n + m) → B) (Fin (M1 * M2)) where
  k := D1.k * D2.k
  K l := (D1.K (finProdFinEquiv.symm l).1 ⊗ₖ D2.K (finProdFinEquiv.symm l).2).submatrix
    finProdFinEquiv.symm (splitE n m B)
  tp := by
    have h : ∀ l : Fin (D1.k * D2.k),
        ((D1.K (finProdFinEquiv.symm l).1 ⊗ₖ D2.K (finProdFinEquiv.symm l).2).submatrix
          finProdFinEquiv.symm (splitE n m B))ᴴ *
        (D1.K (finProdFinEquiv.symm l).1 ⊗ₖ D2.K (finProdFinEquiv.symm l).2).submatrix
          finProdFinEquiv.symm (splitE n m B) =
        (((D1.K (finProdFinEquiv.symm l).1)ᴴ * D1.K (finProdFinEquiv.symm l).1) ⊗ₖ
          ((D2.K (finProdFinEquiv.symm l).2)ᴴ * D2.K (finProdFinEquiv.symm l).2)).submatrix
          (splitE n m B) (splitE n m B) := by
      intro l
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul]
    simp only [h]
    rw [← Fintype.sum_equiv finProdFinEquiv (fun x : Fin D1.k × Fin D2.k =>
        (((D1.K x.1)ᴴ * D1.K x.1) ⊗ₖ ((D2.K x.2)ᴴ * D2.K x.2)).submatrix
          (splitE n m B) (splitE n m B)) _ (fun x => by simp)]
    rw [Fintype.sum_prod_type, kron_sum_sum (fun i => (D1.K i)ᴴ * D1.K i)
      (fun j => (D2.K j)ᴴ * D2.K j), D1.tp, D2.tp, Matrix.one_kronecker_one,
      Matrix.submatrix_one_equiv]

/-- the fidelity functional -/
def Gf {X Y Ev : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Ev] {M : ℕ}
    (D : KrausChannel Y (Fin M)) (V : Matrix (Y × Ev) X ℂ) (ρ : Matrix (Fin M × X) (Fin M × X) ℂ) :
    ℂ :=
  ∑ l, ∑ e, ∑ p, ∑ q, uu D V l e p * ρ p q * star (uu D V l e q)

variable (U : Matrix (B × E) A ℂ)

lemma uu_prod (D1 : KrausChannel (Fin n → B) (Fin M1)) (D2 : KrausChannel (Fin m → B) (Fin M2))
    (l : Fin (D1.k * D2.k)) (e : Fin (n + m) → E) (p : Fin (M1 * M2) × (Fin (n + m) → A)) :
    uu (prodKraus n m M1 M2 D1 D2) (tensorPow U (n + m)) l e p =
      uu D1 (tensorPow U n) (finProdFinEquiv.symm l).1 (splitE n m E e).1 (eRA n m M1 M2 p).1 *
      uu D2 (tensorPow U m) (finProdFinEquiv.symm l).2 (splitE n m E e).2 (eRA n m M1 M2 p).2 := by
  simp only [uu, prodKraus, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensorPow_add,
    eRA_apply]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (splitE n m B) _ _ (fun y => by ring)

end ProdEg

section ProdEg2

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] (n m M1 M2 : ℕ) (U : Matrix (B × E) A ℂ)

lemma Gf_prod (D1 : KrausChannel (Fin n → B) (Fin M1)) (D2 : KrausChannel (Fin m → B) (Fin M2))
    (ρ1 : Matrix (Fin M1 × (Fin n → A)) (Fin M1 × (Fin n → A)) ℂ)
    (ρ2 : Matrix (Fin M2 × (Fin m → A)) (Fin M2 × (Fin m → A)) ℂ) :
    Gf (prodKraus n m M1 M2 D1 D2) (tensorPow U (n + m)) (prodRho n m M1 M2 ρ1 ρ2) =
      Gf D1 (tensorPow U n) ρ1 * Gf D2 (tensorPow U m) ρ2 := by
  unfold Gf
  set Q1 : Fin D1.k → (Fin n → E) → ℂ := fun l1 e1 => ∑ p, ∑ q,
    uu D1 (tensorPow U n) l1 e1 p * ρ1 p q * star (uu D1 (tensorPow U n) l1 e1 q) with hQ1
  set Q2 : Fin D2.k → (Fin m → E) → ℂ := fun l2 e2 => ∑ p, ∑ q,
    uu D2 (tensorPow U m) l2 e2 p * ρ2 p q * star (uu D2 (tensorPow U m) l2 e2 q) with hQ2
  have hQ : ∀ (l : Fin (prodKraus n m M1 M2 D1 D2).k) (e : Fin (n + m) → E),
      ∑ p, ∑ q, uu (prodKraus n m M1 M2 D1 D2) (tensorPow U (n + m)) l e p *
        prodRho n m M1 M2 ρ1 ρ2 p q *
        star (uu (prodKraus n m M1 M2 D1 D2) (tensorPow U (n + m)) l e q) =
      Q1 (finProdFinEquiv.symm l).1 (splitE n m E e).1 *
        Q2 (finProdFinEquiv.symm l).2 (splitE n m E e).2 := by
    intro l e
    simp only [uu_prod n m M1 M2 U D1 D2 l e]
    simp only [prodRho, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
    set u1 := uu D1 (tensorPow U n) (finProdFinEquiv.symm l).1 (splitE n m E e).1
    set u2 := uu D2 (tensorPow U m) (finProdFinEquiv.symm l).2 (splitE n m E e).2
    rw [sum_sum_equiv (eRA n m M1 M2) (eRA n m M1 M2) (fun c d => u1 c.1 * u2 c.2 *
      (ρ1 c.1 d.1 * ρ2 c.2 d.2) * star (u1 d.1 * u2 d.2))]
    rw [hQ1, hQ2]
    simp only
    rw [← sum_sum_prod]
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun d _ => ?_))
    rw [star_mul']
    ring
  simp only [hQ]
  exact (sum_sum_equiv (finProdFinEquiv.symm : Fin (prodKraus n m M1 M2 D1 D2).k ≃ Fin D1.k × Fin D2.k)
    (splitE n m E) (fun c d => Q1 c.1 d.1 * Q2 c.2 d.2)).trans (sum_sum_prod Q1 Q2)

lemma Q_nonneg {P : Type*} [Fintype P] (u : P → ℂ) (ρ : Matrix P P ℂ) (hρ : ρ.PosSemidef) :
    0 ≤ ∑ p, ∑ q, u p * ρ p q * star (u q) := by
  have h := hρ.dotProduct_mulVec_nonneg (fun p => star (u p))
  convert h using 1
  simp only [dotProduct, mulVec, Pi.star_apply, star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
  ring

lemma Gf_nonneg {X Y Ev : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Ev] {M : ℕ}
    (D : KrausChannel Y (Fin M)) (V : Matrix (Y × Ev) X ℂ) (ρ : Matrix (Fin M × X) (Fin M × X) ℂ)
    (hρ : ρ.PosSemidef) : 0 ≤ Gf D V ρ := by
  unfold Gf
  exact Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun e _ => Q_nonneg _ ρ hρ))

lemma egFid_eq (M : ℕ) (ρ : Matrix (Fin M × (Fin n → A)) (Fin M × (Fin n → A)) ℂ)
    (D : KrausChannel (Fin n → B) (Fin M)) :
    egFidelity U n M ρ D = ((1 / (M : ℂ)) * Gf D (tensorPow U n) ρ).re := by
  unfold egFidelity
  rw [eg_formula]
  rfl

lemma egFid_prod (D1 : KrausChannel (Fin n → B) (Fin M1)) (D2 : KrausChannel (Fin m → B) (Fin M2))
    (ρ1 : Matrix (Fin M1 × (Fin n → A)) (Fin M1 × (Fin n → A)) ℂ)
    (ρ2 : Matrix (Fin M2 × (Fin m → A)) (Fin M2 × (Fin m → A)) ℂ)
    (h1 : ρ1.PosSemidef) (h2 : ρ2.PosSemidef) :
    egFidelity U (n + m) (M1 * M2) (prodRho n m M1 M2 ρ1 ρ2) (prodKraus n m M1 M2 D1 D2) =
      egFidelity U n M1 ρ1 D1 * egFidelity U m M2 ρ2 D2 := by
  rw [egFid_eq, egFid_eq, egFid_eq, Gf_prod]
  have g1 := Gf_nonneg D1 (tensorPow U n) ρ1 h1
  have g2 := Gf_nonneg D2 (tensorPow U m) ρ2 h2
  have i1 : (Gf D1 (tensorPow U n) ρ1).im = 0 := (Complex.nonneg_iff.mp g1).2.symm
  have i2 : (Gf D2 (tensorPow U m) ρ2).im = 0 := (Complex.nonneg_iff.mp g2).2.symm
  have e : (1 / ((M1 * M2 : ℕ) : ℂ)) * (Gf D1 (tensorPow U n) ρ1 * Gf D2 (tensorPow U m) ρ2) =
      ((1 / (M1 : ℂ)) * Gf D1 (tensorPow U n) ρ1) * ((1 / (M2 : ℂ)) * Gf D2 (tensorPow U m) ρ2) := by
    push_cast
    ring
  rw [e, Complex.mul_re]
  have j1 : ((1 / (M1 : ℂ)) * Gf D1 (tensorPow U n) ρ1).im = 0 := by
    rw [Complex.mul_im, i1]
    simp
  rw [j1, zero_mul, sub_zero]

end ProdEg2

section EgBounds

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] (U : Matrix (B × E) A ℂ)

lemma egFid_le_one (hU : IsIsometry U) (n M : ℕ) (hM : 1 ≤ M)
    (ρ : Matrix (Fin M × (Fin n → A)) (Fin M × (Fin n → A)) ℂ) (hρ : IsDensity ρ)
    (D : KrausChannel (Fin n → B) (Fin M)) : egFidelity U n M ρ D ≤ 1 := by
  unfold egFidelity
  have hX := applyRight_psd D _ (chanRef_psd (tensorPow U n) ρ hρ.1)
  calc (Matrix.trace (maxEnt M * D.applyRight (chanRef (tensorPow U n) ρ))).re
      ≤ (Matrix.trace (D.applyRight (chanRef (tensorPow U n) ρ))).re :=
        maxEnt_trace_le M hM _ hX
    _ = (Matrix.trace ρ).re := by
        rw [trace_applyRight, trace_chanRef _ (tensorPow_iso U hU n)]
    _ = 1 := by rw [hρ.2]; simp

lemma egFid_nonneg (n M : ℕ) (ρ : Matrix (Fin M × (Fin n → A)) (Fin M × (Fin n → A)) ℂ)
    (hρ : IsDensity ρ) (D : KrausChannel (Fin n → B) (Fin M)) : 0 ≤ egFidelity U n M ρ D := by
  rw [egFid_eq]
  have g := Gf_nonneg D (tensorPow U n) ρ hρ.1
  have hi : (Gf D (tensorPow U n) ρ).im = 0 := (Complex.nonneg_iff.mp g).2.symm
  have hr : 0 ≤ (Gf D (tensorPow U n) ρ).re := (Complex.nonneg_iff.mp g).1
  rw [Complex.mul_re, hi, mul_zero, sub_zero]
  apply mul_nonneg _ hr
  simp only [one_div, Complex.inv_re, Complex.natCast_re, Complex.normSq_natCast]
  positivity

/-- the trivial decoder `ρ ↦ |0⟩⟨0|` -/
noncomputable def trivDec (n M : ℕ) (hM : 1 ≤ M) : KrausChannel (Fin n → B) (Fin M) where
  k := Fintype.card (Fin n → B)
  K l := Matrix.single (⟨0, hM⟩ : Fin M) ((Fintype.equivFin (Fin n → B)).symm l) 1
  tp := by
    ext y y'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
      Matrix.one_apply]
    rw [← Fintype.sum_equiv (Fintype.equivFin (Fin n → B)) (fun z => ∑ i : Fin M,
      star (if (⟨0, hM⟩ : Fin M) = i ∧ z = y then (1 : ℂ) else 0) *
        (if (⟨0, hM⟩ : Fin M) = i ∧ z = y' then 1 else 0)) _ (fun z => by simp)]
    rw [Finset.sum_comm, Finset.sum_eq_single (⟨0, hM⟩ : Fin M)]
    · by_cases h : y = y'
      · subst h
        rw [Finset.sum_eq_single y]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro z _
        by_cases hz : z = y
        · subst hz
          simp [h]
        · simp [hz]
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro z _
      simp [Ne.symm hb]
    · simp

lemma egFid_triv (hU : IsIsometry U) (n M : ℕ) (hM : 1 ≤ M) (a0 : A) :
    egFidelity U n M (Matrix.single ((⟨0, hM⟩ : Fin M), fun _ => a0)
      ((⟨0, hM⟩ : Fin M), fun _ => a0) 1) (trivDec n M hM) = 1 / (M : ℝ) := by
  rw [egFid_eq]
  set p0 : Fin M × (Fin n → A) := ((⟨0, hM⟩ : Fin M), fun _ => a0)
  have hG : Gf (trivDec n M hM) (tensorPow U n) (Matrix.single p0 p0 1) = 1 := by
    unfold Gf
    have hQ : ∀ l e, ∑ p, ∑ q, uu (trivDec n M hM) (tensorPow U n) l e p *
        (Matrix.single p0 p0 (1 : ℂ)) p q * star (uu (trivDec n M hM) (tensorPow U n) l e q) =
        star (tensorPow U n ((Fintype.equivFin (Fin n → B)).symm l, e) p0.2) *
          tensorPow U n ((Fintype.equivFin (Fin n → B)).symm l, e) p0.2 := by
      intro l e
      rw [Finset.sum_eq_single p0, Finset.sum_eq_single p0]
      · simp only [Matrix.single_apply, and_self, if_true, mul_one]
        have hu : uu (trivDec n M hM) (tensorPow U n) l e p0 =
            tensorPow U n ((Fintype.equivFin (Fin n → B)).symm l, e) p0.2 := by
          unfold uu trivDec
          simp only [Matrix.single_apply]
          rw [Finset.sum_eq_single ((Fintype.equivFin (Fin n → B)).symm l)]
          · simp [p0]
          · intro b _ hb
            simp [Ne.symm hb]
          · simp
        rw [hu, mul_comm]
      · intro b _ hb
        simp [Matrix.single_apply, Ne.symm hb]
      · simp
      · intro b _ hb
        apply Finset.sum_eq_zero
        intro q _
        simp [Matrix.single_apply, Ne.symm hb]
      · simp
    simp only [hQ]
    have hiso := congrFun (congrFun (tensorPow_iso U hU n) p0.2) p0.2
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Fintype.sum_prod_type] at hiso
    rw [← hiso]
    exact Fintype.sum_equiv ((Fintype.equivFin (Fin n → B)).symm :
      Fin (trivDec (B := B) n M hM).k ≃ (Fin n → B)) _ _
      (fun l => by simp only [Matrix.conjTranspose_apply])
  rw [hG]
  simp

end EgBounds

section Fekete

lemma fekete_wrap (F : ℕ → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hpos : ∀ n, 1 ≤ n → 0 < F n) (hle : ∀ n, 1 ≤ n → F n ≤ 1)
    (hmul : ∀ m n, 1 ≤ m → 1 ≤ n → F m * F n ≤ F (m + n))
    (hlow : ∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (-((n : ℝ) * r + 1)) ≤ F n) :
    ∃ L ∈ Set.Icc 0 r, Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 1)) * Real.logb 2 (F (k + 1)))
      atTop (𝓝 L) := by
  set u : ℕ → ℝ := fun n => if n = 0 then 0 else -Real.logb 2 (F n) with hu
  have hsub : Subadditive u := by
    intro a b
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [hu]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [hu]
    have hab : a + b ≠ 0 := by omega
    simp only [hu, if_neg hab, if_neg (Nat.pos_iff_ne_zero.mp ha), if_neg (Nat.pos_iff_ne_zero.mp hb)]
    have h1 := hmul a b ha hb
    have h2 : Real.logb 2 (F a * F b) ≤ Real.logb 2 (F (a + b)) :=
      Real.logb_le_logb_of_le (by norm_num) (mul_pos (hpos a ha) (hpos b hb)) h1
    rw [Real.logb_mul (hpos a ha).ne' (hpos b hb).ne'] at h2
    linarith
  have hnn : ∀ n, 0 ≤ u n := by
    intro n
    simp only [hu]
    split_ifs with h
    · exact le_refl _
    · have : Real.logb 2 (F n) ≤ 0 :=
        Real.logb_nonpos (by norm_num) (hpos n (by omega)).le (hle n (by omega))
      linarith
  have hupper : ∀ n : ℕ, u n / n ≤ r + 1 / n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hu, hr]
    have hl := hlow n hn
    have h3 : -((n : ℝ) * r + 1) ≤ Real.logb 2 (F n) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (hpos n hn)]
      exact hl
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [hu, if_neg (Nat.pos_iff_ne_zero.mp hn)]
    rw [div_le_iff₀ hn']
    have : (r + 1 / (n : ℝ)) * n = n * r + 1 := by field_simp
    rw [this]
    linarith
  have hbdd : BddBelow (Set.range fun n => u n / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hnn n) (Nat.cast_nonneg _)⟩
  have hlim := hsub.tendsto_lim hbdd
  refine ⟨hsub.lim, ⟨?_, ?_⟩, ?_⟩
  · exact ge_of_tendsto hlim (Eventually.of_forall (fun n => div_nonneg (hnn n) (Nat.cast_nonneg _)))
  · have h2 : Tendsto (fun n : ℕ => r + 1 / (n : ℝ)) atTop (𝓝 r) := by
      have := (tendsto_const_nhds (x := r)).add tendsto_one_div_atTop_nhds_zero_nat
      simpa using this
    exact le_of_tendsto_of_tendsto' hlim h2 hupper
  · have := hlim.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun k => ?_)
    simp only [Function.comp, hu, Nat.add_one_ne_zero, if_false]
    push_cast
    ring

end Fekete

section Fstar

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] (U : Matrix (B × E) A ℂ)

lemma M_pos {n : ℕ} {r : ℝ} {M : ℕ} (h : (2 : ℝ) ^ ((n : ℝ) * r) ≤ M) : 1 ≤ M := by
  have h1 : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * r) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < M := lt_of_lt_of_le h1 h
  exact_mod_cast h2

lemma egSet_bdd (hU : IsIsometry U) (n : ℕ) (r : ℝ) :
    BddAbove {F : ℝ | ∃ (M : ℕ) (ρ : Matrix (Fin M × (Fin n → A)) (Fin M × (Fin n → A)) ℂ)
      (D : KrausChannel (Fin n → B) (Fin M)),
        (2 : ℝ) ^ ((n : ℝ) * r) ≤ M ∧ IsDensity ρ ∧ F = egFidelity U n M ρ D} := by
  refine ⟨1, ?_⟩
  rintro F ⟨M, ρ, D, hM, hρ, rfl⟩
  exact egFid_le_one U hU n M (M_pos hM) ρ hρ D

lemma ceil_bounds (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (2 : ℝ) ^ ((n : ℝ) * r) ≤ (⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊ : ℝ) ∧
      (2 : ℝ) ^ (-((n : ℝ) * r + 1)) ≤ 1 / (⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊ : ℝ) := by
  set a := (2 : ℝ) ^ ((n : ℝ) * r) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow (by norm_num) (by positivity)
  refine ⟨Nat.le_ceil a, ?_⟩
  have hc : (⌈a⌉₊ : ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
  have hc0 : (0 : ℝ) < ⌈a⌉₊ := lt_of_lt_of_le (by linarith) (Nat.le_ceil a)
  have h2 : (2 : ℝ) ^ (-((n : ℝ) * r + 1)) = 1 / (2 * a) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one, ha]
    ring
  rw [h2, one_div_le_one_div (by positivity) hc0]
  linarith

lemma single_density {P : Type*} [Fintype P] [DecidableEq P] (p0 : P) :
    IsDensity (Matrix.single p0 p0 (1 : ℂ)) := by
  refine ⟨?_, Matrix.trace_single_eq_same _ _⟩
  have h : Matrix.single p0 p0 (1 : ℂ) = vecMulVec (Pi.single p0 1) (star (Pi.single p0 1)) := by
    ext i j
    simp only [Matrix.single_apply, vecMulVec_apply, Pi.star_apply, Pi.single_apply]
    by_cases hi : i = p0 <;> by_cases hj : j = p0
    · subst hi; subst hj; simp
    · subst hi; simp [Ne.symm hj] <;> exact hj
    · subst hj; simp [Ne.symm hi] <;> exact hi
    · simp [Ne.symm hi, Ne.symm hj] <;> exact fun _ => hi
  rw [h]
  exact Matrix.posSemidef_vecMulVec_self_star _

lemma Fstar_ge (hU : IsIsometry U) [Nonempty A] (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (2 : ℝ) ^ (-((n : ℝ) * r + 1)) ≤ Fstar U n r := by
  obtain ⟨a0⟩ := ‹Nonempty A›
  obtain ⟨hb1, hb2⟩ := ceil_bounds n r hr
  set M0 := ⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊
  have hM0 : 1 ≤ M0 := M_pos hb1
  refine le_trans hb2 ?_
  apply le_csSup (egSet_bdd U hU n r)
  refine ⟨M0, Matrix.single ((⟨0, hM0⟩ : Fin M0), fun _ => a0) ((⟨0, hM0⟩ : Fin M0), fun _ => a0) 1,
    trivDec n M0 hM0, hb1, single_density _, ?_⟩
  rw [egFid_triv U hU n M0 hM0 a0]

lemma Fstar_le_one (hU : IsIsometry U) [Nonempty A] (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Fstar U n r ≤ 1 := by
  obtain ⟨a0⟩ := ‹Nonempty A›
  obtain ⟨hb1, hb2⟩ := ceil_bounds n r hr
  set M0 := ⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊
  have hM0 : 1 ≤ M0 := M_pos hb1
  apply csSup_le
  · exact ⟨_, M0, Matrix.single ((⟨0, hM0⟩ : Fin M0), fun _ => a0) ((⟨0, hM0⟩ : Fin M0), fun _ => a0) 1,
      trivDec n M0 hM0, hb1, single_density _, rfl⟩
  · rintro F ⟨M, ρ, D, hM, hρ, rfl⟩
    exact egFid_le_one U hU n M (M_pos hM) ρ hρ D

lemma Fstar_mul (hU : IsIsometry U) [Nonempty A] (n m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Fstar U n r * Fstar U m r ≤ Fstar U (n + m) r := by
  have hmem : ∀ F1 ∈ {F : ℝ | ∃ (M : ℕ) (ρ : Matrix (Fin M × (Fin n → A)) (Fin M × (Fin n → A)) ℂ)
      (D : KrausChannel (Fin n → B) (Fin M)),
        (2 : ℝ) ^ ((n : ℝ) * r) ≤ M ∧ IsDensity ρ ∧ F = egFidelity U n M ρ D},
      ∀ F2 ∈ {F : ℝ | ∃ (M : ℕ) (ρ : Matrix (Fin M × (Fin m → A)) (Fin M × (Fin m → A)) ℂ)
      (D : KrausChannel (Fin m → B) (Fin M)),
        (2 : ℝ) ^ ((m : ℝ) * r) ≤ M ∧ IsDensity ρ ∧ F = egFidelity U m M ρ D},
      F1 * F2 ≤ Fstar U (n + m) r ∧ 0 ≤ F1 ∧ 0 ≤ F2 := by
    rintro F1 ⟨M1, ρ1, D1, hM1, hρ1, rfl⟩ F2 ⟨M2, ρ2, D2, hM2, hρ2, rfl⟩
    refine ⟨?_, egFid_nonneg U n M1 ρ1 hρ1 D1, egFid_nonneg U m M2 ρ2 hρ2 D2⟩
    apply le_csSup (egSet_bdd U hU (n + m) r)
    refine ⟨M1 * M2, prodRho n m M1 M2 ρ1 ρ2, prodKraus n m M1 M2 D1 D2, ?_,
      prodRho_density n m M1 M2 ρ1 ρ2 hρ1 hρ2, (egFid_prod n m M1 M2 U D1 D2 ρ1 ρ2 hρ1.1 hρ2.1).symm⟩
    have e : (2 : ℝ) ^ (((n + m : ℕ) : ℝ) * r) = (2 : ℝ) ^ ((n : ℝ) * r) * (2 : ℝ) ^ ((m : ℝ) * r) := by
      rw [← Real.rpow_add (by norm_num)]
      push_cast
      ring_nf
    rw [e]
    push_cast
    exact mul_le_mul hM1 hM2 (by positivity) (by positivity)
  -- pass to suprema
  obtain ⟨a0⟩ := ‹Nonempty A›
  have hne : ∀ k : ℕ, {F : ℝ | ∃ (M : ℕ) (ρ : Matrix (Fin M × (Fin k → A)) (Fin M × (Fin k → A)) ℂ)
      (D : KrausChannel (Fin k → B) (Fin M)),
        (2 : ℝ) ^ ((k : ℝ) * r) ≤ M ∧ IsDensity ρ ∧ F = egFidelity U k M ρ D}.Nonempty := by
    intro k
    obtain ⟨hb1, hb2⟩ := ceil_bounds k r hr
    set M0 := ⌈(2 : ℝ) ^ ((k : ℝ) * r)⌉₊
    have hM0 : 1 ≤ M0 := M_pos hb1
    exact ⟨_, M0, Matrix.single ((⟨0, hM0⟩ : Fin M0), fun _ => a0) ((⟨0, hM0⟩ : Fin M0), fun _ => a0) 1,
      trivDec k M0 hM0, hb1, single_density _, rfl⟩
  have hT0 : 0 ≤ Fstar U (n + m) r :=
    le_trans (by positivity) (Fstar_ge U hU (n + m) r hr)
  have hFn0 : 0 < Fstar U n r := lt_of_lt_of_le (by positivity) (Fstar_ge U hU n r hr)
  -- for each F2, `Fstar n * F2 ≤ T`
  have step1 : ∀ F2 ∈ {F : ℝ | ∃ (M : ℕ) (ρ : Matrix (Fin M × (Fin m → A)) (Fin M × (Fin m → A)) ℂ)
      (D : KrausChannel (Fin m → B) (Fin M)),
        (2 : ℝ) ^ ((m : ℝ) * r) ≤ M ∧ IsDensity ρ ∧ F = egFidelity U m M ρ D},
      F2 ≤ Fstar U (n + m) r / Fstar U n r := by
    intro F2 hF2
    rw [le_div_iff₀ hFn0, mul_comm]
    rcases eq_or_lt_of_le (hmem _ (hne n).some_mem F2 hF2).2.2 with h0 | hpos
    · rw [← h0, mul_zero]
      exact hT0
    · rw [← le_div_iff₀ hpos]
      apply csSup_le (hne n)
      intro F1 hF1
      rw [le_div_iff₀ hpos]
      exact (hmem F1 hF1 F2 hF2).1
  have := csSup_le (hne m) step1
  rw [le_div_iff₀ hFn0, mul_comm] at this
  exact this

end Fstar

section EgPart

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] (U : Matrix (B × E) A ℂ)

lemma eg_part (hU : IsIsometry U) (r : ℝ) (hr : 0 ≤ r) :
    ∃ L ∈ Set.Icc 0 r, Tendsto (egExpSeq U r) atTop (𝓝 L) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · refine ⟨0, ⟨le_refl 0, hr⟩, ?_⟩
    have h0 : ∀ k : ℕ, egExpSeq U r k = 0 := by
      intro k
      unfold egExpSeq Fstar
      have : {F : ℝ | ∃ (M : ℕ) (ρ : Matrix (Fin M × (Fin (k + 1) → A)) (Fin M × (Fin (k + 1) → A)) ℂ)
          (D : KrausChannel (Fin (k + 1) → B) (Fin M)),
            (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r) ≤ M ∧ IsDensity ρ ∧
              F = egFidelity U (k + 1) M ρ D} = ∅ := by
        ext F
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨M, ρ, D, hM, hρ, rfl⟩
        have h := hρ.2
        rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at h
        exact zero_ne_one h
      rw [this, Real.sSup_empty, Real.logb_zero, mul_zero]
    rw [show egExpSeq U r = fun _ => 0 from funext h0]
    exact tendsto_const_nhds
  · exact fekete_wrap (fun n => Fstar U n r) r hr
      (fun n _ => lt_of_lt_of_le (by positivity) (Fstar_ge U hU n r hr))
      (fun n _ => Fstar_le_one U hU n r hr) (fun m n _ _ => Fstar_mul U hU m n r hr)
      (fun n _ => Fstar_ge U hU n r hr)

end EgPart

section ClProd

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] (U : Matrix (B × E) A ℂ) (n m M1 M2 : ℕ)

lemma slice_prod (e : Fin (n + m) → E) :
    slice (tensorPow U (n + m)) e =
      (slice (tensorPow U n) (splitE n m E e).1 ⊗ₖ slice (tensorPow U m) (splitE n m E e).2).submatrix
        (splitE n m B) (splitE n m A) := by
  ext y x
  simp only [slice, Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    tensorPow_add]

lemma chan_prod (X1 : Matrix (Fin n → A) (Fin n → A) ℂ) (X2 : Matrix (Fin m → A) (Fin m → A) ℂ) :
    chan (tensorPow U (n + m)) ((X1 ⊗ₖ X2).submatrix (splitE n m A) (splitE n m A)) =
      (chan (tensorPow U n) X1 ⊗ₖ chan (tensorPow U m) X2).submatrix (splitE n m B)
        (splitE n m B) := by
  rw [chan_eq_sum, chan_eq_sum, chan_eq_sum]
  have h : ∀ e : Fin (n + m) → E, slice (tensorPow U (n + m)) e *
      (X1 ⊗ₖ X2).submatrix (splitE n m A) (splitE n m A) * (slice (tensorPow U (n + m)) e)ᴴ =
      ((slice (tensorPow U n) (splitE n m E e).1 * X1 * (slice (tensorPow U n) (splitE n m E e).1)ᴴ) ⊗ₖ
        (slice (tensorPow U m) (splitE n m E e).2 * X2 *
          (slice (tensorPow U m) (splitE n m E e).2)ᴴ)).submatrix (splitE n m B) (splitE n m B) := by
    intro e
    rw [slice_prod, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul]
  simp only [h]
  rw [Fintype.sum_equiv (splitE n m E) _ (fun p : (Fin n → E) × (Fin m → E) =>
    ((slice (tensorPow U n) p.1 * X1 * (slice (tensorPow U n) p.1)ᴴ) ⊗ₖ
        (slice (tensorPow U m) p.2 * X2 * (slice (tensorPow U m) p.2)ᴴ)).submatrix (splitE n m B)
          (splitE n m B)) (fun e => rfl)]
  rw [Fintype.sum_prod_type]
  exact kron_sum_sum (fun e1 => slice (tensorPow U n) e1 * X1 * (slice (tensorPow U n) e1)ᴴ)
    (fun e2 => slice (tensorPow U m) e2 * X2 * (slice (tensorPow U m) e2)ᴴ) _ _

lemma trace_prod_kron {P1 P2 S : Type*} [Fintype P1] [Fintype P2] [Fintype S]
    (Y1 D1 : Matrix P1 P1 ℂ) (Y2 D2 : Matrix P2 P2 ℂ) (σ : S ≃ P1 × P2) :
    Matrix.trace ((Y1 ⊗ₖ Y2).submatrix σ σ * (D1 ⊗ₖ D2).submatrix σ σ) =
      Matrix.trace (Y1 * D1) * Matrix.trace (Y2 * D2) := by
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, trace_submatrix_equiv',
    Matrix.trace_kronecker]

def prodStates (ρ1 : Fin M1 → Matrix (Fin n → A) (Fin n → A) ℂ)
    (ρ2 : Fin M2 → Matrix (Fin m → A) (Fin m → A) ℂ) :
    Fin (M1 * M2) → Matrix (Fin (n + m) → A) (Fin (n + m) → A) ℂ :=
  fun k => (ρ1 (finProdFinEquiv.symm k).1 ⊗ₖ ρ2 (finProdFinEquiv.symm k).2).submatrix
    (splitE n m A) (splitE n m A)

def prodPOVM (D1 : Fin M1 → Matrix (Fin n → B) (Fin n → B) ℂ)
    (D2 : Fin M2 → Matrix (Fin m → B) (Fin m → B) ℂ) :
    Fin (M1 * M2) → Matrix (Fin (n + m) → B) (Fin (n + m) → B) ℂ :=
  fun k => (D1 (finProdFinEquiv.symm k).1 ⊗ₖ D2 (finProdFinEquiv.symm k).2).submatrix
    (splitE n m B) (splitE n m B)

lemma prodStates_density (ρ1 : Fin M1 → Matrix (Fin n → A) (Fin n → A) ℂ)
    (ρ2 : Fin M2 → Matrix (Fin m → A) (Fin m → A) ℂ) (h1 : ∀ k, IsDensity (ρ1 k))
    (h2 : ∀ k, IsDensity (ρ2 k)) : ∀ k, IsDensity (prodStates n m M1 M2 ρ1 ρ2 k) := by
  intro k
  refine ⟨((h1 _).1.kronecker (h2 _).1).submatrix _, ?_⟩
  rw [prodStates, trace_submatrix_equiv', Matrix.trace_kronecker, (h1 _).2, (h2 _).2, one_mul]

lemma prodPOVM_isPOVM (D1 : Fin M1 → Matrix (Fin n → B) (Fin n → B) ℂ)
    (D2 : Fin M2 → Matrix (Fin m → B) (Fin m → B) ℂ) (h1 : IsPOVM D1) (h2 : IsPOVM D2) :
    IsPOVM (prodPOVM n m M1 M2 D1 D2) := by
  refine ⟨fun k => ((h1.1 _).kronecker (h2.1 _)).submatrix _, ?_⟩
  unfold prodPOVM
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin M1 × Fin M2 =>
    (D1 p.1 ⊗ₖ D2 p.2).submatrix (splitE n m B) (splitE n m B)) (fun k => rfl)]
  rw [Fintype.sum_prod_type, kron_sum_sum, h1.2, h2.2, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

lemma trace_chan_povm_im (V : Matrix ((Fin n → B) × (Fin n → E)) (Fin n → A) ℂ)
    (ρ : Matrix (Fin n → A) (Fin n → A) ℂ) (hρ : ρ.PosSemidef) (D : Matrix (Fin n → B) (Fin n → B) ℂ)
    (hD : D.PosSemidef) : (Matrix.trace (chan V ρ * D)).im = 0 :=
  trace_mul_herm_im _ _ (chan_psd V ρ hρ).1 hD.1

lemma success_prod (ρ1 : Fin M1 → Matrix (Fin n → A) (Fin n → A) ℂ)
    (ρ2 : Fin M2 → Matrix (Fin m → A) (Fin m → A) ℂ) (h1 : ∀ k, IsDensity (ρ1 k))
    (h2 : ∀ k, IsDensity (ρ2 k))
    (D1 : Fin M1 → Matrix (Fin n → B) (Fin n → B) ℂ)
    (D2 : Fin M2 → Matrix (Fin m → B) (Fin m → B) ℂ) (hD1 : IsPOVM D1) (hD2 : IsPOVM D2) :
    successProb U (n + m) (M1 * M2) (prodStates n m M1 M2 ρ1 ρ2) (prodPOVM n m M1 M2 D1 D2) =
      successProb U n M1 ρ1 D1 * successProb U m M2 ρ2 D2 := by
  unfold successProb
  have hterm : ∀ k : Fin (M1 * M2),
      (Matrix.trace (chan (tensorPow U (n + m)) (prodStates n m M1 M2 ρ1 ρ2 k) *
        prodPOVM n m M1 M2 D1 D2 k)).re =
      (Matrix.trace (chan (tensorPow U n) (ρ1 (finProdFinEquiv.symm k).1) *
          D1 (finProdFinEquiv.symm k).1)).re *
        (Matrix.trace (chan (tensorPow U m) (ρ2 (finProdFinEquiv.symm k).2) *
          D2 (finProdFinEquiv.symm k).2)).re := by
    intro k
    rw [prodStates, prodPOVM, chan_prod, trace_prod_kron, Complex.mul_re,
      trace_chan_povm_im n _ _ (h1 _).1 _ (hD1.1 _), zero_mul, sub_zero]
  simp only [hterm]
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin M1 × Fin M2 =>
    (Matrix.trace (chan (tensorPow U n) (ρ1 p.1) * D1 p.1)).re *
      (Matrix.trace (chan (tensorPow U m) (ρ2 p.2) * D2 p.2)).re) (fun k => rfl)]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  push_cast
  ring

end ClProd

section ClBounds

variable {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] (U : Matrix (B × E) A ℂ)

lemma povm_compl {Y : Type*} [Fintype Y] [DecidableEq Y] {M : ℕ}
    (D : Fin M → Matrix Y Y ℂ) (hD : IsPOVM D) (k : Fin M) : (1 - D k).PosSemidef := by
  have h := Finset.add_sum_erase Finset.univ D (Finset.mem_univ k)
  rw [hD.2] at h
  have : 1 - D k = ∑ j ∈ Finset.univ.erase k, D j := by
    rw [← h]
    abel
  rw [this]
  exact Matrix.posSemidef_sum _ (fun j _ => hD.1 j)

lemma success_term_le (hU : IsIsometry U) (n : ℕ) (ρ : Matrix (Fin n → A) (Fin n → A) ℂ)
    (hρ : IsDensity ρ) (Dk : Matrix (Fin n → B) (Fin n → B) ℂ) (hDk : (1 - Dk).PosSemidef) :
    (Matrix.trace (chan (tensorPow U n) ρ * Dk)).re ≤ 1 := by
  have h := trace_mul_psd_nonneg _ _ (chan_psd (tensorPow U n) ρ hρ.1) hDk
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re,
    trace_chan _ (tensorPow_iso U hU n), hρ.2] at h
  simp at h
  linarith

lemma success_le_one (hU : IsIsometry U) (n M : ℕ) (hM : 1 ≤ M)
    (ρ : Fin M → Matrix (Fin n → A) (Fin n → A) ℂ) (hρ : ∀ k, IsDensity (ρ k))
    (D : Fin M → Matrix (Fin n → B) (Fin n → B) ℂ) (hD : IsPOVM D) :
    successProb U n M ρ D ≤ 1 := by
  unfold successProb
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h : ∑ k, (Matrix.trace (chan (tensorPow U n) (ρ k) * D k)).re ≤ ∑ _k : Fin M, (1 : ℝ) :=
    Finset.sum_le_sum (fun k _ => success_term_le U hU n (ρ k) (hρ k) (D k) (povm_compl D hD k))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [one_div, inv_mul_le_iff₀ hM', mul_one]
  exact h

lemma success_nonneg (n M : ℕ) (ρ : Fin M → Matrix (Fin n → A) (Fin n → A) ℂ)
    (hρ : ∀ k, IsDensity (ρ k)) (D : Fin M → Matrix (Fin n → B) (Fin n → B) ℂ) (hD : IsPOVM D) :
    0 ≤ successProb U n M ρ D := by
  unfold successProb
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun k _ =>
    trace_mul_psd_nonneg _ _ (chan_psd (tensorPow U n) (ρ k) (hρ k).1) (hD.1 k))

/-- trivial POVM -/
def trivPOVM (n M : ℕ) (hM : 1 ≤ M) : Fin M → Matrix (Fin n → B) (Fin n → B) ℂ :=
  fun k => if k = (⟨0, hM⟩ : Fin M) then 1 else 0

lemma trivPOVM_isPOVM (n M : ℕ) (hM : 1 ≤ M) : IsPOVM (trivPOVM (B := B) n M hM) := by
  refine ⟨fun k => ?_, ?_⟩
  · unfold trivPOVM
    split_ifs
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  · unfold trivPOVM
    rw [Finset.sum_ite_eq']
    simp

lemma success_triv (hU : IsIsometry U) (n M : ℕ) (hM : 1 ≤ M) (a0 : A) :
    successProb U n M (fun _ => Matrix.single (fun _ => a0) (fun _ => a0) 1)
      (trivPOVM n M hM) = 1 / (M : ℝ) := by
  unfold successProb trivPOVM
  have h : ∀ k : Fin M, (Matrix.trace (chan (tensorPow U n)
      (Matrix.single (fun _ => a0) (fun _ => a0) (1 : ℂ)) *
        (if k = (⟨0, hM⟩ : Fin M) then (1 : Matrix (Fin n → B) (Fin n → B) ℂ) else 0))).re =
      if k = (⟨0, hM⟩ : Fin M) then 1 else 0 := by
    intro k
    split_ifs
    · rw [Matrix.mul_one, trace_chan _ (tensorPow_iso U hU n), Matrix.trace_single_eq_same]
      simp
    · simp
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one]

lemma clSet_bdd (hU : IsIsometry U) (n : ℕ) (r : ℝ) :
    BddAbove {P : ℝ | ∃ (M : ℕ) (ρ : Fin M → Matrix (Fin n → A) (Fin n → A) ℂ)
      (D : Fin M → Matrix (Fin n → B) (Fin n → B) ℂ),
        (2 : ℝ) ^ ((n : ℝ) * r) ≤ M ∧ (∀ k, IsDensity (ρ k)) ∧ IsPOVM D ∧
          P = successProb U n M ρ D} := by
  refine ⟨1, ?_⟩
  rintro P ⟨M, ρ, D, hM, hρ, hD, rfl⟩
  exact success_le_one U hU n M (M_pos hM) ρ hρ D hD

lemma Pstar_ge (hU : IsIsometry U) [Nonempty A] (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (2 : ℝ) ^ (-((n : ℝ) * r + 1)) ≤ Pstar U n r := by
  obtain ⟨a0⟩ := ‹Nonempty A›
  obtain ⟨hb1, hb2⟩ := ceil_bounds n r hr
  set M0 := ⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊
  have hM0 : 1 ≤ M0 := M_pos hb1
  refine le_trans hb2 ?_
  apply le_csSup (clSet_bdd U hU n r)
  refine ⟨M0, fun _ => Matrix.single (fun _ => a0) (fun _ => a0) 1, trivPOVM n M0 hM0, hb1,
    fun _ => single_density _, trivPOVM_isPOVM n M0 hM0, ?_⟩
  rw [success_triv U hU n M0 hM0 a0]

lemma clSet_nonempty [Nonempty A] (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    {P : ℝ | ∃ (M : ℕ) (ρ : Fin M → Matrix (Fin n → A) (Fin n → A) ℂ)
      (D : Fin M → Matrix (Fin n → B) (Fin n → B) ℂ),
        (2 : ℝ) ^ ((n : ℝ) * r) ≤ M ∧ (∀ k, IsDensity (ρ k)) ∧ IsPOVM D ∧
          P = successProb U n M ρ D}.Nonempty := by
  obtain ⟨a0⟩ := ‹Nonempty A›
  obtain ⟨hb1, hb2⟩ := ceil_bounds n r hr
  set M0 := ⌈(2 : ℝ) ^ ((n : ℝ) * r)⌉₊
  have hM0 : 1 ≤ M0 := M_pos hb1
  exact ⟨_, M0, fun _ => Matrix.single (fun _ => a0) (fun _ => a0) 1, trivPOVM n M0 hM0, hb1,
    fun _ => single_density _, trivPOVM_isPOVM n M0 hM0, rfl⟩

lemma Pstar_le_one (hU : IsIsometry U) [Nonempty A] (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Pstar U n r ≤ 1 := by
  apply csSup_le (clSet_nonempty U n r hr)
  rintro P ⟨M, ρ, D, hM, hρ, hD, rfl⟩
  exact success_le_one U hU n M (M_pos hM) ρ hρ D hD

lemma Pstar_mul (hU : IsIsometry U) [Nonempty A] (n m : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    Pstar U n r * Pstar U m r ≤ Pstar U (n + m) r := by
  have hmem : ∀ P1 ∈ {P : ℝ | ∃ (M : ℕ) (ρ : Fin M → Matrix (Fin n → A) (Fin n → A) ℂ)
      (D : Fin M → Matrix (Fin n → B) (Fin n → B) ℂ),
        (2 : ℝ) ^ ((n : ℝ) * r) ≤ M ∧ (∀ k, IsDensity (ρ k)) ∧ IsPOVM D ∧
          P = successProb U n M ρ D},
      ∀ P2 ∈ {P : ℝ | ∃ (M : ℕ) (ρ : Fin M → Matrix (Fin m → A) (Fin m → A) ℂ)
      (D : Fin M → Matrix (Fin m → B) (Fin m → B) ℂ),
        (2 : ℝ) ^ ((m : ℝ) * r) ≤ M ∧ (∀ k, IsDensity (ρ k)) ∧ IsPOVM D ∧
          P = successProb U m M ρ D},
      P1 * P2 ≤ Pstar U (n + m) r ∧ 0 ≤ P1 ∧ 0 ≤ P2 := by
    rintro P1 ⟨M1, ρ1, D1, hM1, hρ1, hD1, rfl⟩ P2 ⟨M2, ρ2, D2, hM2, hρ2, hD2, rfl⟩
    refine ⟨?_, success_nonneg U n M1 ρ1 hρ1 D1 hD1, success_nonneg U m M2 ρ2 hρ2 D2 hD2⟩
    apply le_csSup (clSet_bdd U hU (n + m) r)
    refine ⟨M1 * M2, prodStates n m M1 M2 ρ1 ρ2, prodPOVM n m M1 M2 D1 D2, ?_,
      prodStates_density n m M1 M2 ρ1 ρ2 hρ1 hρ2, prodPOVM_isPOVM n m M1 M2 D1 D2 hD1 hD2,
      (success_prod U n m M1 M2 ρ1 ρ2 hρ1 hρ2 D1 D2 hD1 hD2).symm⟩
    have e : (2 : ℝ) ^ (((n + m : ℕ) : ℝ) * r) = (2 : ℝ) ^ ((n : ℝ) * r) * (2 : ℝ) ^ ((m : ℝ) * r) := by
      rw [← Real.rpow_add (by norm_num)]
      push_cast
      ring_nf
    rw [e]
    push_cast
    exact mul_le_mul hM1 hM2 (by positivity) (by positivity)
  have hT0 : 0 ≤ Pstar U (n + m) r :=
    le_trans (by positivity) (Pstar_ge U hU (n + m) r hr)
  have hFn0 : 0 < Pstar U n r := lt_of_lt_of_le (by positivity) (Pstar_ge U hU n r hr)
  have step1 : ∀ P2 ∈ {P : ℝ | ∃ (M : ℕ) (ρ : Fin M → Matrix (Fin m → A) (Fin m → A) ℂ)
      (D : Fin M → Matrix (Fin m → B) (Fin m → B) ℂ),
        (2 : ℝ) ^ ((m : ℝ) * r) ≤ M ∧ (∀ k, IsDensity (ρ k)) ∧ IsPOVM D ∧
          P = successProb U m M ρ D},
      P2 ≤ Pstar U (n + m) r / Pstar U n r := by
    intro P2 hP2
    rw [le_div_iff₀ hFn0, mul_comm]
    rcases eq_or_lt_of_le (hmem _ (clSet_nonempty U n r hr).some_mem P2 hP2).2.2 with h0 | hpos
    · rw [← h0, mul_zero]
      exact hT0
    · rw [← le_div_iff₀ hpos]
      apply csSup_le (clSet_nonempty U n r hr)
      intro P1 hP1
      rw [le_div_iff₀ hpos]
      exact (hmem P1 hP1 P2 hP2).1
  have := csSup_le (clSet_nonempty U m r hr) step1
  rw [le_div_iff₀ hFn0, mul_comm] at this
  exact this

lemma cl_part (hU : IsIsometry U) (r : ℝ) (hr : 0 ≤ r) :
    ∃ L ∈ Set.Icc 0 r, Tendsto (cExpSeq U r) atTop (𝓝 L) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · refine ⟨0, ⟨le_refl 0, hr⟩, ?_⟩
    have h0 : ∀ k : ℕ, cExpSeq U r k = 0 := by
      intro k
      unfold cExpSeq Pstar
      have : {P : ℝ | ∃ (M : ℕ) (ρ : Fin M → Matrix (Fin (k + 1) → A) (Fin (k + 1) → A) ℂ)
          (D : Fin M → Matrix (Fin (k + 1) → B) (Fin (k + 1) → B) ℂ),
            (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * r) ≤ M ∧ (∀ j, IsDensity (ρ j)) ∧ IsPOVM D ∧
              P = successProb U (k + 1) M ρ D} = ∅ := by
        ext P
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨M, ρ, D, hM, hρ, hD, rfl⟩
        have h := (hρ ⟨0, M_pos hM⟩).2
        rw [Matrix.trace, Finset.univ_eq_empty, Finset.sum_empty] at h
        exact zero_ne_one h
      rw [this, Real.sSup_empty, Real.logb_zero, mul_zero]
    rw [show cExpSeq U r = fun _ => 0 from funext h0]
    exact tendsto_const_nhds
  · exact fekete_wrap (fun n => Pstar U n r) r hr
      (fun n _ => lt_of_lt_of_le (by positivity) (Pstar_ge U hU n r hr))
      (fun n _ => Pstar_le_one U hU n r hr) (fun m n _ _ => Pstar_mul U hU m n r hr)
      (fun n _ => Pstar_ge U hU n r hr)

theorem main (hU : IsIsometry U) (r : ℝ) (hr : 0 ≤ r) :
    (∃ L ∈ Set.Icc 0 r, Tendsto (egExpSeq U r) atTop (𝓝 L)) ∧
    (∃ L ∈ Set.Icc 0 r, Tendsto (cExpSeq U r) atTop (𝓝 L)) :=
  ⟨eg_part U hU r hr, cl_part U hU r hr⟩

end ClBounds

end E22
end QCapStrongConverse

open QCapStrongConverse
/-- **Eqs. (22)–(23) (existence of the strong-converse exponents).** arXiv:2609.08998v1,
Eqs. (22)–(23), p. 7. For every `r ≥ 0` the limits
`E_sc,eg(r, 𝒩) = lim_n −(1/n) log F⋆_eg(n, r)` and `E_sc,c(r, 𝒩) = lim_n −(1/n) log P⋆_s(n, r)`
exist and lie in `[0, r]`. -/
theorem solution {A B E : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E]
    (U : Matrix (B × E) A ℂ) (hU : IsIsometry U) (r : ℝ) (hr : 0 ≤ r) :
    (∃ L ∈ Set.Icc 0 r, Tendsto (egExpSeq U r) atTop (𝓝 L)) ∧
    (∃ L ∈ Set.Icc 0 r, Tendsto (cExpSeq U r) atTop (𝓝 L)) :=
  QCapStrongConverse.E22.main U hU r hr
