-- Prove2me | solution 1 for FermiLeeYang.attractive_hubbard
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:38:14.374768+00:00
-- url     : https://prove2.me/submissions/1c4fa042-b5b8-4333-8ff2-86f055f14ba8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_03.hex_49.Def_FermiLeeYang_Models
import Theorems.hex_ec.hex_01.Thm_FermiLeeYang_theorem_2

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.longLine false

noncomputable section

open Matrix
open scoped ComplexOrder

open FermiLeeYang

open FermiCap.Gaussian (pauliString pauliX pauliY pauliZ majorana Qubits)

namespace A8Eq3

private abbrev Site := Matrix (Fin 2) (Fin 2) ℂ

variable {n : ℕ}

private lemma string_mul (P Q : Fin n → Site) :
    pauliString P * pauliString Q = pauliString (fun k => P k * Q k) := by
  ext x y
  simp only [pauliString, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => Fin 2)
    (fun k b => P k (x k) b * Q k b (y k))).symm

private lemma string_one :
    pauliString (fun _ : Fin n => 1) = (1 : Op n) := by
  ext x y
  simp only [pauliString, Matrix.one_apply, Fintype.prod_boole]
  split_ifs with h h' h'
  · rfl
  · exact (h' (funext h)).elim
  · exact (h (congrFun h')).elim
  · rfl

private lemma string_entry (P : Fin n → Site) (i : Fin n) (x y : Qubits n) :
    pauliString P x y = P i (x i) (y i) *
      ∏ k ∈ Finset.univ.erase i, P k (x k) (y k) :=
  (Finset.mul_prod_erase _ (fun k => P k (x k) (y k)) (Finset.mem_univ i)).symm

private def siteAt (i : Fin n) (P : Site) (k : Fin n) : Site :=
  if k < i then pauliZ else if k = i then P else 1

private def jw (i : Fin n) (P : Site) : Op n := pauliString (siteAt i P)

private def lower : Site := !![0, 1; 0, 0]

private lemma lower_eq :
    lower = (1 / 2 : ℂ) • (pauliX + Complex.I • pauliY) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [lower, pauliX, pauliY, Complex.I_mul_I]

private lemma ann_jw (i : Fin n) : ann n i = jw i lower := by
  have he : majorana n ⟨2 * i.val, by omega⟩ = jw i pauliX := by
    unfold majorana jw
    congr 1
    funext k
    simp [siteAt, ← Fin.ext_iff]
  have ho : majorana n ⟨2 * i.val + 1, by omega⟩ = jw i pauliY := by
    unfold majorana jw
    congr 1
    funext k
    simp [siteAt, ← Fin.ext_iff, show (2 * i.val + 1) / 2 = i.val by omega,
      show (2 * i.val + 1) % 2 = 1 by omega]
  rw [ann, GaussTesting.annihilator, he, ho]
  ext x y
  simp only [jw, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, string_entry _ i x y]
  have h (P : Site) : (∏ k ∈ Finset.univ.erase i, siteAt i P k (x k) (y k)) =
      ∏ k ∈ Finset.univ.erase i, siteAt i lower k (x k) (y k) := by
    apply Finset.prod_congr rfl
    intro k hk
    simp [siteAt, (Finset.mem_erase.mp hk).1]
  rw [h pauliX, h pauliY]
  simp only [siteAt, lt_self_iff_false, ↓reduceIte, lower_eq, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]
  ring

private lemma cre_jw (i : Fin n) : cre n i = jw i lowerᴴ := by
  have hZ : pauliZᴴ = pauliZ := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliZ]
  have h (k : Fin n) : (siteAt i lower k)ᴴ = siteAt i lowerᴴ k := by
    unfold siteAt
    split_ifs <;> simp [hZ]
  rw [cre, ann_jw]
  ext x y
  simp only [jw, pauliString, Matrix.conjTranspose_apply, star_prod]
  apply Finset.prod_congr rfl
  intro k _
  exact congrArg (fun M : Site => M (x k) (y k)) (h k)

private lemma z_sq : pauliZ * pauliZ = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, pauliZ]

private lemma jw_same (i : Fin n) (P Q : Site) (c : ℂ) (hc : P * Q + Q * P = c • (1 : Site)) :
    jw i P * jw i Q + jw i Q * jw i P = c • (1 : Op n) := by
  have h (A B : Site) (x y : Qubits n) :
      (∏ k ∈ Finset.univ.erase i, (siteAt i A k * siteAt i B k) (x k) (y k)) =
      ∏ k ∈ Finset.univ.erase i, (1 : Site) (x k) (y k) := by
    apply Finset.prod_congr rfl
    intro k hk
    by_cases hki : k < i <;> simp [siteAt, hki, (Finset.mem_erase.mp hk).1, z_sq]
  rw [jw, jw, string_mul, string_mul, ← string_one]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, string_entry _ i x y, h]
  rw [← add_mul]
  simpa [siteAt, mul_assoc] using
    congrArg (fun M : Site => M (x i) (y i) *
      ∏ k ∈ Finset.univ.erase i, (1 : Site) (x k) (y k)) hc

private lemma jw_lt {i j : Fin n} (hij : i < j) (P Q : Site)
    (hP : P * pauliZ + pauliZ * P = 0) :
    jw i P * jw j Q + jw j Q * jw i P = 0 := by
  have h (x y : Qubits n) :
      (∏ k ∈ Finset.univ.erase i, (siteAt i P k * siteAt j Q k) (x k) (y k)) =
      ∏ k ∈ Finset.univ.erase i, (siteAt j Q k * siteAt i P k) (x k) (y k) := by
    apply Finset.prod_congr rfl
    intro k hk
    by_cases hki : k < i
    · simp [siteAt, hki, lt_trans hki hij]
    · simp [siteAt, hki, (Finset.mem_erase.mp hk).1]
  rw [jw, jw, string_mul, string_mul]
  ext x y
  simp only [Matrix.add_apply, string_entry _ i x y, h, Matrix.zero_apply]
  rw [← add_mul]
  have hi := congrArg (fun M : Site => M (x i) (y i)) hP
  simp only [Matrix.add_apply, Matrix.zero_apply] at hi
  simp [siteAt, hij, hi]

private lemma jw_sum (v w : Fin n → ℂ) (P Q : Site) (c : ℂ)
    (hP : P * pauliZ + pauliZ * P = 0) (hQ : Q * pauliZ + pauliZ * Q = 0)
    (hc : P * Q + Q * P = c • (1 : Site)) :
    (∑ i, v i • jw i P) * (∑ j, w j • jw j Q) +
      (∑ j, w j • jw j Q) * (∑ i, v i • jw i P) = ((v ⬝ᵥ w) * c) • (1 : Op n) := by
  have h (i j : Fin n) : jw i P * jw j Q + jw j Q * jw i P =
      if i = j then c • (1 : Op n) else 0 := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [if_neg hij.ne, jw_lt hij _ _ hP]
    · rw [if_pos rfl, jw_same i P Q c hc]
    · rw [if_neg hij.ne', add_comm, jw_lt hij _ _ hQ]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, dotProduct,
    Finset.sum_mul, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  simp_rw [smul_mul_smul_comm, mul_comm (w _) (v i), ← smul_add, h]
  simp [smul_ite, smul_smul]

private lemma lower_z : lower * pauliZ + pauliZ * lower = 0 := by
  ext a b
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp [lower, pauliZ]

private lemma ann_sum (v : Fin n → ℂ) : annV v = ∑ i, (star v) i • jw i lower := by
  simp [annV, creV, cre, Matrix.conjTranspose_sum, ann_jw]

private lemma ann_cre (v w : Fin n → ℂ) :
    annV v * creV w + creV w * annV v = (star v ⬝ᵥ w) • (1 : Op n) := by
  have hz : lowerᴴ * pauliZ + pauliZ * lowerᴴ = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, lower, pauliZ]
  have hc : lower * lowerᴴ + lowerᴴ * lower = (1 : ℂ) • (1 : Site) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> simp [lower]
  simp only [ann_sum, creV, cre_jw]
  rw [jw_sum _ _ _ _ 1 lower_z hz hc, mul_one]

private lemma ann_ann (v w : Fin n → ℂ) :
    annV v * annV w + annV w * annV v = 0 := by
  have hc : lower * lower + lower * lower = (0 : ℂ) • (1 : Site) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [lower]
  rw [ann_sum, ann_sum, jw_sum _ _ _ _ 0 lower_z lower_z hc, mul_zero, zero_smul]

private lemma cre_cre (v w : Fin n → ℂ) :
    creV v * creV w + creV w * creV v = 0 := by
  simpa [annV] using congrArg Matrix.conjTranspose (ann_ann w v)

private lemma sq_zero (A : Op n) (h : A * A + A * A = 0) : A * A = 0 := by
  ext x y
  simpa using congrArg (fun M : Op n => M x y) h


/-- The adjoint of `q⁺` is `q⁻`. -/
lemma qop_adj {N : ℕ} (v w : Fin N → ℂ) : (qop 1 v w)ᴴ = qop (-1) v w := by
  simp [qop, numV, annV, neg_div]
  rw [← smul_neg, neg_sub]

lemma qop_adj' {N : ℕ} (v w : Fin N → ℂ) : (qop (-1) v w)ᴴ = qop 1 v w := by
  rw [← qop_adj, conjTranspose_conjTranspose]

/-- The pair identity: `-2U(q⁺q⁻ + q⁻q⁺) = -4U(n(v) - 1/2)(n(w) - 1/2) - U`, via normal ordering of
the canonical anticommutation relations. -/
lemma pair_core {N : ℕ} (v w : Fin N → ℂ) (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1)
    (hvw : star v ⬝ᵥ w = 0) (U : ℝ) :
    (-2 * (U : ℂ)) • (qop 1 v w * qop (-1) v w + qop (-1) v w * qop 1 v w) =
      (-4 * (U : ℂ)) • ((numV v - (1 / 2 : ℂ) • 1) * (numV w - (1 / 2 : ℂ) • 1)) - (U : ℂ) • 1 := by
  have hwv : star w ⬝ᵥ v = 0 := by
    have : star w ⬝ᵥ v = star (star v ⬝ᵥ w) := by
      simp [dotProduct, star_sum, mul_comm]
    rw [this, hvw, star_zero]
  have hAC := ann_cre v v
  have hBD := ann_cre w w
  have hAD := ann_cre v w
  have hBC := ann_cre w v
  rw [hv, one_smul] at hAC
  rw [hw, one_smul] at hBD
  rw [hvw, zero_smul] at hAD
  rw [hwv, zero_smul] at hBC
  have hAB := ann_ann v w
  have hCD := cre_cre v w
  have hAA := sq_zero _ (ann_ann v v)
  have hBB := sq_zero _ (ann_ann w w)
  have hCC := sq_zero _ (cre_cre v v)
  have hDD := sq_zero _ (cre_cre w w)
  unfold qop numV
  generalize annV v = A at *
  generalize annV w = B at *
  generalize creV v = C at *
  generalize creV w = D at *
  have rAC : A * C = 1 - C * A := eq_sub_of_add_eq hAC
  have rBD : B * D = 1 - D * B := eq_sub_of_add_eq hBD
  have rAD : A * D = -(D * A) := eq_neg_of_add_eq_zero_left hAD
  have rBC : B * C = -(C * B) := eq_neg_of_add_eq_zero_left hBC
  have rBA : B * A = -(A * B) := (neg_eq_of_add_eq_zero_right hAB).symm
  have rDC : D * C = -(C * D) := (neg_eq_of_add_eq_zero_right hCD).symm
  have rAC' : ∀ X : Op N, A * (C * X) = X - C * (A * X) := by
    intro X; rw [← mul_assoc, rAC, sub_mul, one_mul, mul_assoc]
  have rBD' : ∀ X : Op N, B * (D * X) = X - D * (B * X) := by
    intro X; rw [← mul_assoc, rBD, sub_mul, one_mul, mul_assoc]
  have rAD' : ∀ X : Op N, A * (D * X) = -(D * (A * X)) := by
    intro X; rw [← mul_assoc, rAD, neg_mul, mul_assoc]
  have rBC' : ∀ X : Op N, B * (C * X) = -(C * (B * X)) := by
    intro X; rw [← mul_assoc, rBC, neg_mul, mul_assoc]
  have rBA' : ∀ X : Op N, B * (A * X) = -(A * (B * X)) := by
    intro X; rw [← mul_assoc, rBA, neg_mul, mul_assoc]
  have rDC' : ∀ X : Op N, D * (C * X) = -(C * (D * X)) := by
    intro X; rw [← mul_assoc, rDC, neg_mul, mul_assoc]
  have hAA' : ∀ X : Op N, A * (A * X) = 0 := by intro X; rw [← mul_assoc, hAA, zero_mul]
  have hBB' : ∀ X : Op N, B * (B * X) = 0 := by intro X; rw [← mul_assoc, hBB, zero_mul]
  have hCC' : ∀ X : Op N, C * (C * X) = 0 := by intro X; rw [← mul_assoc, hCC, zero_mul]
  have hDD' : ∀ X : Op N, D * (D * X) = 0 := by intro X; rw [← mul_assoc, hDD, zero_mul]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, mul_one, one_mul, mul_assoc, mul_neg, neg_mul, smul_neg, neg_neg,
    rAC, rAC', rBD, rBD', rAD, rAD', rBC, rBC', rBA, rBA', rDC, rDC', hAA, hAA', hBB, hBB',
    hCC, hCC', hDD, hDD', mul_zero, zero_mul, smul_zero, neg_zero, sub_zero, zero_sub,
    add_zero, zero_add]
  module

/-- The two interaction terms with `(r, s) = (q⁺, q⁻), (q⁻, q⁺)` and equal couplings. -/
lemma vint_pair {N : ℕ} (v w : Fin N → ℂ) (hv : star v ⬝ᵥ v = 1) (hw : star w ⬝ᵥ w = 1)
    (hvw : star v ⬝ᵥ w = 0) (U : ℝ) :
    Vint ![U, U] ![⟨true, v, w, hv, hw, hvw⟩, ⟨false, v, w, hv, hw, hvw⟩]
        ![⟨false, v, w, hv, hw, hvw⟩, ⟨true, v, w, hv, hw, hvw⟩] =
      (-2 * (U : ℂ)) • (qop 1 v w * qop (-1) v w + qop (-1) v w * qop 1 v w) := by
  simp only [Vint, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, QOp.op,
    QOp.sign, if_true, Bool.false_eq_true, if_false]
  rw [qop_adj, qop_adj']
  module

lemma numV_basisVec {N : ℕ} (i : Fin N) : numV (basisVec i) = num N i := by
  have hc : creV (basisVec i) = cre N i := by
    simp [creV, basisVec, Pi.single_apply]
  simp only [numV, annV, hc, num, FermiHubbardMix.numOp, cre, conjTranspose_conjTranspose]

lemma basisVec_norm {N : ℕ} (i : Fin N) : star (basisVec i) ⬝ᵥ basisVec i = 1 := by
  simp [basisVec, dotProduct, Pi.single_apply]

lemma basisVec_orth {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    star (basisVec i) ⬝ᵥ basisVec j = 0 := by
  simp [basisVec, dotProduct, Pi.single_apply, hij, Ne.symm hij]

/-- The element `q^±_{e_i, e_j}` of `𝒬` for a pair `i < j`. -/
def mkQ {N : ℕ} (b : Bool) (p : {p : Fin N × Fin N // p.1 < p.2}) : QOp N :=
  ⟨b, basisVec p.1.1, basisVec p.1.2, basisVec_norm _, basisVec_norm _,
    basisVec_orth (ne_of_lt p.2)⟩

lemma sum_lt_eq {N : ℕ} (g : Fin N → Fin N → Op N) :
    (∑ i, ∑ j, if i < j then g i j else 0) =
      ∑ p : {p : Fin N × Fin N // p.1 < p.2}, g p.1.1 p.1.2 := by
  rw [← Fintype.sum_prod_type' (f := fun i j => if i < j then g i j else 0)]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (s := Finset.univ.filter (fun x : Fin N × Fin N => x.1 < x.2))
    (p := fun x => x.1 < x.2) (by simp) (fun x => g x.1 x.2)

end A8Eq3

namespace A8T1

/-- A family of fermionic modes in a ring: annihilators `a`, creators `c` with the canonical
anticommutation relations. -/
structure Fermi (R : Type*) [Ring R] (ι : Type*) [DecidableEq ι] where
  a : ι → R
  c : ι → R
  ac : ∀ x y, a x * c y + c y * a x = if x = y then 1 else 0
  aa : ∀ x y, a x * a y + a y * a x = 0
  cc : ∀ x y, c x * c y + c y * c x = 0
  a_sq : ∀ x, a x * a x = 0
  c_sq : ∀ x, c x * c x = 0

namespace Fermi

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] (F : Fermi R ι)

/-- The number operator. -/
def n (x : ι) : R := F.c x * F.a x

lemma ac_self (x : ι) : F.a x * F.c x = 1 - F.c x * F.a x := by
  have h := F.ac x x
  rw [if_pos rfl] at h
  exact eq_sub_of_add_eq h

lemma ac_ne {x y : ι} (h : x ≠ y) : F.a x * F.c y = -(F.c y * F.a x) := by
  have h' := F.ac x y
  rw [if_neg h] at h'
  exact eq_neg_of_add_eq_zero_left h'

lemma ca_ne {x y : ι} (h : x ≠ y) : F.c x * F.a y = -(F.a y * F.c x) := by
  rw [F.ac_ne (Ne.symm h), neg_neg]

lemma aa' (x y : ι) : F.a x * F.a y = -(F.a y * F.a x) := eq_neg_of_add_eq_zero_left (F.aa x y)

lemma cc' (x y : ι) : F.c x * F.c y = -(F.c y * F.c x) := eq_neg_of_add_eq_zero_left (F.cc x y)

lemma n_c_self (x : ι) : F.n x * F.c x = F.c x := by
  unfold n
  rw [mul_assoc, F.ac_self, mul_sub, mul_one, ← mul_assoc, F.c_sq, zero_mul, sub_zero]

lemma c_n_self (x : ι) : F.c x * F.n x = 0 := by
  unfold n
  rw [← mul_assoc, F.c_sq, zero_mul]

lemma a_n_self (x : ι) : F.a x * F.n x = F.a x := by
  unfold n
  rw [← mul_assoc, F.ac_self, sub_mul, one_mul, mul_assoc, F.a_sq, mul_zero, sub_zero]

lemma n_a_self (x : ι) : F.n x * F.a x = 0 := by
  unfold n
  rw [mul_assoc, F.a_sq, mul_zero]

lemma n_idem (x : ι) : F.n x * F.n x = F.n x := by
  show (F.c x * F.a x) * F.n x = F.n x
  rw [mul_assoc, F.a_n_self]
  rfl

lemma n_c_ne {x y : ι} (h : x ≠ y) : F.n x * F.c y = F.c y * F.n x := by
  unfold n
  rw [mul_assoc, F.ac_ne h, mul_neg, ← mul_assoc, F.cc' x y, neg_mul, neg_neg, mul_assoc]

lemma n_a_ne {x y : ι} (h : x ≠ y) : F.n x * F.a y = F.a y * F.n x := by
  unfold n
  rw [mul_assoc, F.aa' x y, mul_neg, ← mul_assoc, F.ca_ne h, neg_mul, neg_neg, mul_assoc]

lemma n_comm (x y : ι) : Commute (F.n x) (F.n y) := by
  by_cases h : x = y
  · subst h
    exact Commute.refl _
  · show (F.c x * F.a x) * F.n y = F.n y * (F.c x * F.a x)
    rw [mul_assoc, ← F.n_a_ne (Ne.symm h), ← mul_assoc, ← F.n_c_ne (Ne.symm h), mul_assoc]

lemma comm_c_ne {x y : ι} (h : x ≠ y) : Commute (F.n x) (F.c y) := F.n_c_ne h

lemma comm_a_ne {x y : ι} (h : x ≠ y) : Commute (F.n x) (F.a y) := F.n_a_ne h

end Fermi

namespace Fermi

variable {R : Type*} [Ring R] {ι : Type*} [DecidableEq ι] (F : Fermi R ι)

/-- The Majorana operator `a_x† + a_x`. -/
def gam (x : ι) : R := F.c x + F.a x

lemma gam_sq (x : ι) : F.gam x * F.gam x = 1 := by
  unfold gam
  have h := F.ac x x
  rw [if_pos rfl] at h
  rw [add_mul, mul_add, mul_add, F.c_sq, F.a_sq, zero_add, add_zero, add_comm (F.c x * F.a x)]
  exact h

lemma gam_a_self (x : ι) : F.gam x * F.a x * F.gam x = F.c x := by
  unfold gam
  rw [add_mul, F.a_sq, add_zero, mul_add, mul_assoc, mul_assoc, F.a_sq, mul_zero, add_zero,
    F.ac_self, mul_sub, mul_one, ← mul_assoc, F.c_sq, zero_mul, sub_zero]

lemma gam_a_ne {x y : ι} (h : x ≠ y) : F.gam x * F.a y * F.gam x = -F.a y := by
  have e1 : F.gam x * F.a y = -(F.a y * F.gam x) := by
    unfold gam
    rw [add_mul, mul_add, F.ca_ne h, F.aa' x y, neg_add]
  rw [e1, neg_mul, mul_assoc, F.gam_sq, mul_one]

lemma gam_c_ne {x y : ι} (h : x ≠ y) : F.gam x * F.c y * F.gam x = -F.c y := by
  have e1 : F.gam x * F.c y = -(F.c y * F.gam x) := by
    unfold gam
    rw [add_mul, mul_add, F.cc' x y, F.ac_ne h, neg_add]
  rw [e1, neg_mul, mul_assoc, F.gam_sq, mul_one]

/-- Product of Majoranas along a list. -/
def G (L : List ι) : R := (L.map F.gam).prod

/-- The reversed product. -/
def Gr (L : List ι) : R := (L.reverse.map F.gam).prod

lemma G_cons (x : ι) (L : List ι) : F.G (x :: L) = F.gam x * F.G L := by simp [G]

lemma Gr_cons (x : ι) (L : List ι) : F.Gr (x :: L) = F.Gr L * F.gam x := by simp [Gr]

lemma G_Gr (L : List ι) : F.G L * F.Gr L = 1 := by
  induction L with
  | nil => simp [G, Gr]
  | cons x L ih =>
    rw [F.G_cons, F.Gr_cons, mul_assoc, ← mul_assoc (F.G L), ih, one_mul, F.gam_sq]

lemma Gr_G (L : List ι) : F.Gr L * F.G L = 1 := by
  induction L with
  | nil => simp [G, Gr]
  | cons x L ih =>
    rw [F.G_cons, F.Gr_cons, mul_assoc, ← mul_assoc (F.gam x), F.gam_sq, one_mul, ih]

lemma G_conj (L : List ι) (hL : L.Nodup) (y : ι) :
    F.G L * F.a y * F.Gr L =
      if y ∈ L then ((-1 : ℤ) ^ (L.length - 1)) • F.c y else ((-1 : ℤ) ^ L.length) • F.a y := by
  induction L with
  | nil => simp [G, Gr]
  | cons x L ih =>
    rw [List.nodup_cons] at hL
    have ih' := ih hL.2
    have e : F.G (x :: L) * F.a y * F.Gr (x :: L) = F.gam x * (F.G L * F.a y * F.Gr L) * F.gam x := by
      rw [F.G_cons, F.Gr_cons]
      simp only [mul_assoc]
    rw [e, ih']
    by_cases hyx : y = x
    · subst hyx
      rw [if_neg hL.1, if_pos List.mem_cons_self]
      simp only [mul_smul_comm, smul_mul_assoc, F.gam_a_self]
      simp
    · by_cases hyL : y ∈ L
      · rw [if_pos hyL, if_pos (List.mem_cons_of_mem _ hyL)]
        simp only [mul_smul_comm, smul_mul_assoc, F.gam_c_ne (Ne.symm hyx), smul_neg]
        have hlen : L.length ≠ 0 := by
          intro h0
          rw [List.length_eq_zero_iff] at h0
          rw [h0] at hyL
          simp at hyL
        rw [List.length_cons, Nat.add_sub_cancel, ← neg_smul]
        congr 1
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hlen
        rw [hm, Nat.succ_sub_one, pow_succ]
        ring
      · have hy' : y ∉ x :: L := by
          intro h
          rcases List.mem_cons.mp h with h | h
          · exact hyx h
          · exact hyL h
        rw [if_neg hyL, if_neg hy']
        simp only [mul_smul_comm, smul_mul_assoc, F.gam_a_ne (Ne.symm hyx), smul_neg]
        rw [List.length_cons, pow_succ, ← neg_smul]
        congr 1
        ring

/-- The parity operator `1 - 2 n_z` of one mode. -/
def par (z : ι) : R := 1 - F.n z - F.n z

lemma par_comm_n (z x : ι) : Commute (F.par z) (F.n x) :=
  ((Commute.one_left _).sub_left (F.n_comm z x)).sub_left (F.n_comm z x)

lemma par_sq (z : ι) : F.par z * F.par z = 1 := by
  unfold par
  have h := F.n_idem z
  simp only [sub_mul, mul_sub, one_mul, mul_one, h]
  abel

lemma par_a_self (z : ι) : F.par z * F.a z * F.par z = -F.a z := by
  unfold par
  simp only [sub_mul, mul_sub, one_mul, mul_one, F.n_a_self, F.a_n_self, zero_mul, mul_zero,
    sub_zero, zero_sub]
  abel

lemma par_c_self (z : ι) : F.par z * F.c z * F.par z = -F.c z := by
  unfold par
  simp only [sub_mul, mul_sub, one_mul, mul_one, F.n_c_self, mul_assoc, F.c_n_self, mul_zero,
    sub_zero, zero_sub]
  abel

lemma par_comm_a {z y : ι} (h : z ≠ y) : Commute (F.par z) (F.a y) :=
  ((Commute.one_left _).sub_left (F.comm_a_ne h)).sub_left (F.comm_a_ne h)

lemma par_comm_c {z y : ι} (h : z ≠ y) : Commute (F.par z) (F.c y) :=
  ((Commute.one_left _).sub_left (F.comm_c_ne h)).sub_left (F.comm_c_ne h)

/-- Product of parities over a list. -/
def Par (T : List ι) : R := (T.map F.par).prod

lemma Par_cons (z : ι) (T : List ι) : F.Par (z :: T) = F.par z * F.Par T := by simp [Par]

lemma par_comm_Par (z : ι) (T : List ι) : Commute (F.par z) (F.Par T) := by
  unfold Par
  apply Commute.list_prod_right
  intro w hw
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
  exact ((Commute.one_right _).sub_right (F.par_comm_n z v)).sub_right (F.par_comm_n z v)

lemma Par_sq (T : List ι) : F.Par T * F.Par T = 1 := by
  induction T with
  | nil => simp [Par]
  | cons z T ih =>
    rw [F.Par_cons, mul_assoc, ← mul_assoc (F.Par T), ← (F.par_comm_Par z T).eq, mul_assoc, ih,
      mul_one, F.par_sq]

lemma Par_conj_a (T : List ι) (hT : T.Nodup) (y : ι) :
    F.Par T * F.a y * F.Par T = if y ∈ T then -F.a y else F.a y := by
  induction T with
  | nil => simp [Par]
  | cons z T ih =>
    rw [List.nodup_cons] at hT
    have e : F.Par (z :: T) * F.a y * F.Par (z :: T) = F.par z * (F.Par T * F.a y * F.Par T) * F.par z := by
      rw [F.Par_cons]
      have hc := congrArg (fun X => F.par z * F.Par T * F.a y * X) (F.par_comm_Par z T).eq
      try simp only at hc
      rw [hc]
      simp only [mul_assoc]
    rw [e, ih hT.2]
    by_cases hyz : y = z
    · subst hyz
      rw [if_neg hT.1, if_pos (List.mem_cons_self), F.par_a_self]
    · have hc := (F.par_comm_a (Ne.symm hyz)).eq
      by_cases hyT : y ∈ T
      · rw [if_pos hyT, if_pos (List.mem_cons_of_mem _ hyT), mul_neg, neg_mul, hc, mul_assoc, F.par_sq,
          mul_one]
      · have hy' : y ∉ z :: T := by
          intro h
          rcases List.mem_cons.mp h with h | h
          · exact hyz h
          · exact hyT h
        rw [if_neg hyT, if_neg hy', hc, mul_assoc, F.par_sq, mul_one]

lemma Par_conj_c (T : List ι) (hT : T.Nodup) (y : ι) :
    F.Par T * F.c y * F.Par T = if y ∈ T then -F.c y else F.c y := by
  induction T with
  | nil => simp [Par]
  | cons z T ih =>
    rw [List.nodup_cons] at hT
    have e : F.Par (z :: T) * F.c y * F.Par (z :: T) = F.par z * (F.Par T * F.c y * F.Par T) * F.par z := by
      rw [F.Par_cons]
      have hc := congrArg (fun X => F.par z * F.Par T * F.c y * X) (F.par_comm_Par z T).eq
      try simp only at hc
      rw [hc]
      simp only [mul_assoc]
    rw [e, ih hT.2]
    by_cases hyz : y = z
    · subst hyz
      rw [if_neg hT.1, if_pos (List.mem_cons_self), F.par_c_self]
    · have hc := (F.par_comm_c (Ne.symm hyz)).eq
      by_cases hyT : y ∈ T
      · rw [if_pos hyT, if_pos (List.mem_cons_of_mem _ hyT), mul_neg, neg_mul, hc, mul_assoc, F.par_sq,
          mul_one]
      · have hy' : y ∉ z :: T := by
          intro h
          rcases List.mem_cons.mp h with h | h
          · exact hyz h
          · exact hyT h
        rw [if_neg hyT, if_neg hy', hc, mul_assoc, F.par_sq, mul_one]

end Fermi


end A8T1

namespace A8ZF

open A8Eq3 A8T1

section FockGen

variable {ι : Type*} [DecidableEq ι] {N : ℕ} (e : ι ≃ Fin N)

lemma creV_bv (k : Fin N) : creV (basisVec k) = cre N k := by
  simp [creV, basisVec, Pi.single_apply]

lemma annV_bv (k : Fin N) : annV (basisVec k) = ann N k := by
  simp only [annV, creV_bv, cre, conjTranspose_conjTranspose]

lemma dot_bv (x y : ι) :
    star (basisVec (e x)) ⬝ᵥ basisVec (e y) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst h
    rw [if_pos rfl]
    exact basisVec_norm _
  · rw [if_neg h]
    exact basisVec_orth (fun h' => h (e.injective h'))

/-- The labelled Jordan–Wigner modes form a fermionic family. -/
def fock : Fermi (Op N) ι where
  a x := annAt e x
  c x := creAt e x
  ac x y := by
    have h := ann_cre (basisVec (e x)) (basisVec (e y))
    rw [annV_bv, creV_bv, dot_bv] at h
    simp only [annAt, creAt]
    rw [h]
    split_ifs <;> simp
  aa x y := by
    have h := ann_ann (basisVec (e x)) (basisVec (e y))
    rwa [annV_bv, annV_bv] at h
  cc x y := by
    have h := cre_cre (basisVec (e x)) (basisVec (e y))
    rwa [creV_bv, creV_bv] at h
  a_sq x := by
    have h := sq_zero _ (ann_ann (basisVec (e x)) (basisVec (e x)))
    rwa [annV_bv] at h
  c_sq x := by
    have h := sq_zero _ (cre_cre (basisVec (e x)) (basisVec (e x)))
    rwa [creV_bv] at h

lemma fock_a (x : ι) : (fock e).a x = annAt e x := rfl

lemma fock_c (x : ι) : (fock e).c x = creAt e x := rfl

lemma fock_n (x : ι) : (fock e).n x = numAt e x := by
  show cre N (e x) * ann N (e x) = num N (e x)
  have := numV_basisVec (e x)
  rw [numV, annV_bv, creV_bv] at this
  exact this

lemma c_adj (x : ι) : ((fock e).c x)ᴴ = (fock e).a x := by
  show (cre N (e x))ᴴ = ann N (e x)
  simp only [cre, conjTranspose_conjTranspose]

lemma a_adj (x : ι) : ((fock e).a x)ᴴ = (fock e).c x := rfl

lemma n_adj (x : ι) : ((fock e).n x)ᴴ = (fock e).n x := by
  show ((fock e).c x * (fock e).a x)ᴴ = (fock e).c x * (fock e).a x
  rw [conjTranspose_mul, a_adj, c_adj]

lemma gam_adj (x : ι) : ((fock e).gam x)ᴴ = (fock e).gam x := by
  unfold Fermi.gam
  rw [conjTranspose_add, c_adj, a_adj, add_comm]

lemma G_adj (L : List ι) : ((fock e).G L)ᴴ = (fock e).Gr L := by
  induction L with
  | nil => simp [Fermi.G, Fermi.Gr]
  | cons x L ih => rw [Fermi.G_cons, Fermi.Gr_cons, conjTranspose_mul, ih, gam_adj]

lemma par_adj (z : ι) : ((fock e).par z)ᴴ = (fock e).par z := by
  unfold Fermi.par
  rw [conjTranspose_sub, conjTranspose_sub, conjTranspose_one, n_adj]

lemma Par_adj (T : List ι) : ((fock e).Par T)ᴴ = (fock e).Par T := by
  induction T with
  | nil => simp [Fermi.Par]
  | cons z T ih =>
    rw [Fermi.Par_cons, conjTranspose_mul, ih, par_adj, ((fock e).par_comm_Par z T).eq]

end FockGen

section Unitary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (e : ι ≃ Fin N) (fl : ι → Bool)

/-- The flipped modes. -/
def Lf : List ι := (Finset.univ.filter (fun x : ι => fl x = true)).toList

/-- The unflipped modes. -/
def Ln : List ι := (Finset.univ.filter (fun x : ι => fl x = false)).toList

lemma mem_Lf (x : ι) : x ∈ Lf fl ↔ fl x = true := by simp [Lf]

lemma mem_Ln (x : ι) : x ∈ Ln fl ↔ fl x = false := by simp [Ln]

lemma Lf_nodup : (Lf fl).Nodup := Finset.nodup_toList _

lemma Ln_nodup : (Ln fl).Nodup := Finset.nodup_toList _

/-- The list of modes whose parity corrects the signs. -/
def Tsel : List ι := if Even (Lf fl).length then Lf fl else Ln fl

lemma Tsel_nodup : (Tsel fl).Nodup := by
  unfold Tsel
  split_ifs
  · exact Lf_nodup fl
  · exact Ln_nodup fl

/-- The particle-hole unitary on the flipped modes. -/
def Uop : Op N := (fock e).Par (Tsel fl) * (fock e).G (Lf fl)

lemma Uop_adj : (Uop e fl)ᴴ = (fock e).Gr (Lf fl) * (fock e).Par (Tsel fl) := by
  rw [Uop, conjTranspose_mul, G_adj, Par_adj]

lemma Uop_mul_adj : Uop e fl * (Uop e fl)ᴴ = 1 := by
  rw [Uop_adj, Uop]
  calc (fock e).Par (Tsel fl) * (fock e).G (Lf fl) * ((fock e).Gr (Lf fl) * (fock e).Par (Tsel fl))
      = (fock e).Par (Tsel fl) * ((fock e).G (Lf fl) * (fock e).Gr (Lf fl)) * (fock e).Par (Tsel fl) := by
        simp only [mul_assoc]
    _ = 1 := by rw [Fermi.G_Gr, mul_one, Fermi.Par_sq]

lemma adj_mul_Uop : (Uop e fl)ᴴ * Uop e fl = 1 := by
  rw [Uop_adj, Uop]
  calc (fock e).Gr (Lf fl) * (fock e).Par (Tsel fl) * ((fock e).Par (Tsel fl) * (fock e).G (Lf fl))
      = (fock e).Gr (Lf fl) * ((fock e).Par (Tsel fl) * (fock e).Par (Tsel fl)) * (fock e).G (Lf fl) := by
        simp only [mul_assoc]
    _ = 1 := by rw [Fermi.Par_sq, mul_one, Fermi.Gr_G]

lemma sign_aux (len : ℕ) (h : 1 ≤ len) : ((-1 : ℤ) ^ (len - 1)) = -((-1 : ℤ) ^ len) := by
  conv_rhs => rw [show len = (len - 1) + 1 by omega, pow_succ]
  ring

lemma Uop_conj (y : ι) : Uop e fl * annAt e y * (Uop e fl)ᴴ = particleHole e fl y := by
  have e1 : Uop e fl * annAt e y * (Uop e fl)ᴴ = (fock e).Par (Tsel fl) *
      ((fock e).G (Lf fl) * (fock e).a y * (fock e).Gr (Lf fl)) * (fock e).Par (Tsel fl) := by
    rw [Uop_adj, Uop, fock_a]
    simp only [mul_assoc]
  rw [e1, (fock e).G_conj (Lf fl) (Lf_nodup fl) y]
  unfold particleHole
  by_cases hy : fl y = true
  · have hyL : y ∈ Lf fl := (mem_Lf fl y).mpr hy
    have hlen : 1 ≤ (Lf fl).length := by
      rcases (Lf fl).eq_nil_or_concat with h | ⟨L', b, h⟩
      · rw [h] at hyL
        simp at hyL
      · rw [h]
        simp
    rw [if_pos hyL, if_pos hy]
    simp only [mul_smul_comm, smul_mul_assoc]
    rw [(fock e).Par_conj_c (Tsel fl) (Tsel_nodup fl) y, sign_aux _ hlen]
    unfold Tsel
    by_cases hev : Even (Lf fl).length
    · rw [if_pos hev, if_pos hyL, hev.neg_one_pow, smul_neg, neg_smul, neg_neg, one_smul]
      rfl
    · have hodd : Odd (Lf fl).length := Nat.not_even_iff_odd.mp hev
      have hyU : y ∉ Ln fl := by
        rw [mem_Ln, hy]
        decide
      rw [if_neg hev, if_neg hyU, hodd.neg_one_pow, neg_neg, one_smul]
      rfl
  · have hyL : y ∉ Lf fl := by
      rw [mem_Lf]
      exact hy
    have hy0 : fl y = false := by simpa using hy
    rw [if_neg hyL, if_neg hy]
    simp only [mul_smul_comm, smul_mul_assoc]
    rw [(fock e).Par_conj_a (Tsel fl) (Tsel_nodup fl) y]
    unfold Tsel
    by_cases hev : Even (Lf fl).length
    · rw [if_pos hev, if_neg hyL, hev.neg_one_pow, one_smul]
      rfl
    · have hodd : Odd (Lf fl).length := Nat.not_even_iff_odd.mp hev
      have hyU : y ∈ Ln fl := (mem_Ln fl y).mpr hy0
      rw [if_neg hev, if_pos hyU, hodd.neg_one_pow, smul_neg, neg_smul, neg_neg, one_smul]
      rfl

lemma Uop_implements : Implements e (Uop e fl) (particleHole e fl) := by
  refine ⟨?_, fun x => Uop_conj e fl x⟩
  rw [IsUnitaryOp, Unitary.mem_iff]
  exact ⟨adj_mul_Uop e fl, Uop_mul_adj e fl⟩

lemma Uadj_mem : (Uop e fl)ᴴ ∈ unitary (Op N) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact ⟨Uop_mul_adj e fl, adj_mul_Uop e fl⟩

/-- Conjugation by the particle-hole unitary, as a `⋆`-algebra automorphism. -/
noncomputable def phi : Op N ≃⋆ₐ[ℂ] Op N :=
  Unitary.conjStarAlgAut ℂ (Op N) ⟨(Uop e fl)ᴴ, Uadj_mem e fl⟩

lemma phi_apply (X : Op N) : phi e fl X = (Uop e fl)ᴴ * X * Uop e fl := by
  simp only [phi, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_conjTranspose]

lemma phi_inv (X b : Op N) (h : Uop e fl * X * (Uop e fl)ᴴ = b) : phi e fl b = X := by
  rw [phi_apply, ← h]
  calc (Uop e fl)ᴴ * (Uop e fl * X * (Uop e fl)ᴴ) * Uop e fl
      = ((Uop e fl)ᴴ * Uop e fl) * X * ((Uop e fl)ᴴ * Uop e fl) := by simp only [mul_assoc]
    _ = X := by rw [adj_mul_Uop, one_mul, mul_one]

lemma phi_a_keep (x : ι) (hx : fl x = false) : phi e fl ((fock e).a x) = (fock e).a x := by
  apply phi_inv
  rw [fock_a, Uop_conj]
  unfold particleHole
  simp [hx]

lemma phi_c_keep (x : ι) (hx : fl x = false) : phi e fl ((fock e).c x) = (fock e).c x := by
  rw [← a_adj, ← star_eq_conjTranspose, map_star, phi_a_keep e fl x hx, star_eq_conjTranspose,
    a_adj]

lemma phi_c_flip (x : ι) (hx : fl x = true) : phi e fl ((fock e).c x) = (fock e).a x := by
  apply phi_inv
  rw [fock_a, fock_c, Uop_conj]
  unfold particleHole
  simp [hx]

lemma phi_a_flip (x : ι) (hx : fl x = true) : phi e fl ((fock e).a x) = (fock e).c x := by
  rw [← c_adj, ← star_eq_conjTranspose, map_star, phi_c_flip e fl x hx, star_eq_conjTranspose,
    a_adj]

lemma phi_n_keep (x : ι) (hx : fl x = false) : phi e fl ((fock e).n x) = (fock e).n x := by
  show phi e fl ((fock e).c x * (fock e).a x) = (fock e).c x * (fock e).a x
  rw [map_mul, phi_c_keep e fl x hx, phi_a_keep e fl x hx]

lemma phi_n_flip (x : ι) (hx : fl x = true) : phi e fl ((fock e).n x) = 1 - (fock e).n x := by
  show phi e fl ((fock e).c x * (fock e).a x) = 1 - (fock e).c x * (fock e).a x
  rw [map_mul, phi_c_flip e fl x hx, phi_a_flip e fl x hx, (fock e).ac_self]

end Unitary


section Refl

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ} (e : S × Fin 2 ≃ Fin N)

/-- A reflection `1 - 2 A†A` conjugates an operator anticommuting with `A`. -/
lemma refl_conj (A X : Op N) (κ : ℂ) (hA2 : A * A = 0) (hAA : A * Aᴴ + Aᴴ * A = 1)
    (hXA : X * A + A * X = 0) (hXAd : X * Aᴴ + Aᴴ * X = κ • 1) :
    (1 - 2 * (Aᴴ * A)) * X * (1 - 2 * (Aᴴ * A)) = X - (2 * κ) • A := by
  set n := Aᴴ * A with hn
  set K : Op N := κ • 1 with hK
  have hAd2 : Aᴴ * Aᴴ = 0 := by
    have := congrArg conjTranspose hA2
    rwa [conjTranspose_mul, conjTranspose_zero] at this
  have hAAd : A * Aᴴ = 1 - n := by rw [← hAA]; abel
  have h2 : n * n = n := by
    calc n * n = Aᴴ * (A * Aᴴ) * A := by simp only [hn, mul_assoc]
      _ = n := by
          rw [hAAd]
          simp only [mul_sub, sub_mul, mul_one, hn, ← mul_assoc, hAd2, zero_mul, sub_zero]
  have h3 : A * n = A := by
    calc A * n = (A * Aᴴ) * A := by simp only [hn, mul_assoc]
      _ = A := by rw [hAAd, sub_mul, one_mul, hn, mul_assoc, hA2, mul_zero, sub_zero]
  have hXA' : A * X = -(X * A) := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, hXA]
  have hXAd' : Aᴴ * X = K - X * Aᴴ := by rw [← hXAd]; abel
  have h1 : n * X = X * n - K * A := by
    calc n * X = Aᴴ * (A * X) := by rw [hn, mul_assoc]
      _ = -((Aᴴ * X) * A) := by rw [hXA', mul_neg, mul_assoc]
      _ = X * n - K * A := by rw [hXAd', sub_mul, hn, mul_assoc]; abel
  have hKc : ∀ Y : Op N, K * Y = Y * K := fun Y => by
    rw [hK, smul_one_mul, mul_smul_one]
  have e1 : (1 - 2 * n) * X * (1 - 2 * n) = X - 2 * (n * X) - 2 * (X * n) + 4 * (n * X * n) := by
    noncomm_ring
  have e2 : n * X * n = X * n - K * A := by
    rw [h1, sub_mul, mul_assoc X n n, h2, mul_assoc K A n, h3]
  rw [e1, e2, h1]
  have e3 : X - 2 * (X * n - K * A) - 2 * (X * n) + 4 * (X * n - K * A) = X - 2 * (K * A) := by
    noncomm_ring
  rw [e3, hK, smul_one_mul]
  congr 1
  rw [mul_smul_comm, two_mul, ← two_smul ℂ, smul_smul, mul_comm]

end Refl

section Hadamard

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ} (e : S × Fin 2 ≃ Fin N)

/-- The first component of the reflection axis. -/
noncomputable def u0 : ℝ := Real.sqrt (2 - Real.sqrt 2) / 2

/-- The second component of the reflection axis. -/
noncomputable def u1 : ℝ := -(Real.sqrt (2 + Real.sqrt 2) / 2)

lemma u_facts : u0 ^ 2 + u1 ^ 2 = 1 ∧ 1 - 2 * u0 ^ 2 = (Real.sqrt 2)⁻¹ ∧
    -(2 * u0 * u1) = (Real.sqrt 2)⁻¹ ∧ 1 - 2 * u1 ^ 2 = -(Real.sqrt 2)⁻¹ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith
  have h0 : u0 ^ 2 = (2 - Real.sqrt 2) / 4 := by
    unfold u0
    rw [div_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have h1 : u1 ^ 2 = (2 + Real.sqrt 2) / 4 := by
    unfold u1
    rw [neg_sq, div_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have h01 : u0 * u1 = -(Real.sqrt 2 / 4) := by
    unfold u0 u1
    have : Real.sqrt (2 - Real.sqrt 2) * Real.sqrt (2 + Real.sqrt 2) = Real.sqrt 2 := by
      rw [← Real.sqrt_mul (by linarith)]
      congr 1
      nlinarith
    calc Real.sqrt (2 - Real.sqrt 2) / 2 * -(Real.sqrt (2 + Real.sqrt 2) / 2)
        = -(Real.sqrt (2 - Real.sqrt 2) * Real.sqrt (2 + Real.sqrt 2)) / 4 := by ring
      _ = _ := by rw [this]; ring
  have hinv : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    nlinarith
  refine ⟨by rw [h0, h1]; ring, by rw [h0, hinv]; ring, ?_, by rw [h1, hinv]; ring⟩
  rw [hinv, mul_assoc, h01]
  ring

/-- The reflection axis mode at site `i`. -/
noncomputable def Am (i : S) : Op N :=
  ((u0 : ℝ) : ℂ) • (fock e).a (i, 0) + ((u1 : ℝ) : ℂ) • (fock e).a (i, 1)

/-- The reflection `1 - 2 A_i†A_i`. -/
noncomputable def Pm (i : S) : Op N := 1 - 2 * ((Am e i)ᴴ * Am e i)

lemma Am_adj (i : S) :
    (Am e i)ᴴ = ((u0 : ℝ) : ℂ) • (fock e).c (i, 0) + ((u1 : ℝ) : ℂ) • (fock e).c (i, 1) := by
  unfold Am
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, a_adj, a_adj]
  simp

lemma Am_sq (i : S) : Am e i * Am e i = 0 := by
  unfold Am
  simp only [mul_add, add_mul, smul_mul_smul_comm, (fock e).a_sq, smul_zero, zero_add, add_zero]
  rw [(fock e).aa' (i, 1) (i, 0), smul_neg, mul_comm ((u1 : ℝ) : ℂ)]
  abel

lemma Am_car (i : S) : Am e i * (Am e i)ᴴ + (Am e i)ᴴ * Am e i = 1 := by
  rw [Am_adj]
  unfold Am
  have hne : ((i, 0) : S × Fin 2) ≠ (i, 1) := by
    intro h
    have := congrArg Prod.snd h
    simp at this
  simp only [mul_add, add_mul, smul_mul_smul_comm]
  rw [(fock e).ac_self, (fock e).ac_self, (fock e).ac_ne hne, (fock e).ac_ne (Ne.symm hne)]
  have hu := u_facts.1
  have hu' : ((u0 : ℝ) : ℂ) * ((u0 : ℝ) : ℂ) + ((u1 : ℝ) : ℂ) * ((u1 : ℝ) : ℂ) = 1 := by
    have : u0 * u0 + u1 * u1 = 1 := by rw [← hu]; ring
    exact_mod_cast this
  calc _ = (((u0 : ℝ) : ℂ) * ((u0 : ℝ) : ℂ) + ((u1 : ℝ) : ℂ) * ((u1 : ℝ) : ℂ)) • (1 : Op N) := by
        module
    _ = 1 := by rw [hu', one_smul]

lemma a_Am (x : S × Fin 2) (i : S) : (fock e).a x * Am e i + Am e i * (fock e).a x = 0 := by
  unfold Am
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  rw [(fock e).aa' (i, 0) x, (fock e).aa' (i, 1) x]
  simp only [smul_neg]
  abel

lemma a_Amd (x : S × Fin 2) (i : S) :
    (fock e).a x * (Am e i)ᴴ + (Am e i)ᴴ * (fock e).a x =
      (if x = (i, 0) then ((u0 : ℝ) : ℂ) else if x = (i, 1) then ((u1 : ℝ) : ℂ) else 0) • 1 := by
  rw [Am_adj]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have h0 := (fock e).ac x (i, 0)
  have h1 := (fock e).ac x (i, 1)
  have e1 : ((u0 : ℝ) : ℂ) • ((fock e).a x * (fock e).c (i, 0)) +
      ((u1 : ℝ) : ℂ) • ((fock e).a x * (fock e).c (i, 1)) +
      (((u0 : ℝ) : ℂ) • ((fock e).c (i, 0) * (fock e).a x) +
        ((u1 : ℝ) : ℂ) • ((fock e).c (i, 1) * (fock e).a x)) =
      ((u0 : ℝ) : ℂ) • ((fock e).a x * (fock e).c (i, 0) + (fock e).c (i, 0) * (fock e).a x) +
      ((u1 : ℝ) : ℂ) • ((fock e).a x * (fock e).c (i, 1) + (fock e).c (i, 1) * (fock e).a x) := by
    simp only [smul_add]
    abel
  rw [e1, h0, h1]
  by_cases hx0 : x = (i, 0)
  · have hx1 : x ≠ (i, 1) := by rw [hx0]; intro h; have := congrArg Prod.snd h; simp at this
    rw [if_pos hx0, if_neg hx1, if_pos hx0]
    simp
  · by_cases hx1 : x = (i, 1)
    · rw [if_neg hx0, if_pos hx1, if_neg hx0, if_pos hx1]
      simp
    · rw [if_neg hx0, if_neg hx1, if_neg hx0, if_neg hx1]
      simp

lemma Am_Am (k i : S) (h : k ≠ i) : Am e k * Am e i + Am e i * Am e k = 0 := by
  have e1 : Am e k * Am e i + Am e i * Am e k =
      ((u0 : ℝ) : ℂ) • ((fock e).a (k, 0) * Am e i + Am e i * (fock e).a (k, 0)) +
      ((u1 : ℝ) : ℂ) • ((fock e).a (k, 1) * Am e i + Am e i * (fock e).a (k, 1)) := by
    unfold Am
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    module
  rw [e1, a_Am, a_Am, smul_zero, smul_zero, add_zero]

lemma Am_Amd (k i : S) (h : k ≠ i) : Am e k * (Am e i)ᴴ + (Am e i)ᴴ * Am e k = 0 := by
  have h0 := a_Amd e (k, 0) i
  have h1 := a_Amd e (k, 1) i
  have hk0 : ((k, 0) : S × Fin 2) ≠ (i, 0) := fun hh => h (congrArg Prod.fst hh)
  have hk0' : ((k, 0) : S × Fin 2) ≠ (i, 1) := fun hh => h (congrArg Prod.fst hh)
  have hk1 : ((k, 1) : S × Fin 2) ≠ (i, 0) := fun hh => h (congrArg Prod.fst hh)
  have hk1' : ((k, 1) : S × Fin 2) ≠ (i, 1) := fun hh => h (congrArg Prod.fst hh)
  rw [if_neg hk0, if_neg hk0', zero_smul] at h0
  rw [if_neg hk1, if_neg hk1', zero_smul] at h1
  have e1 : Am e k * (Am e i)ᴴ + (Am e i)ᴴ * Am e k =
      ((u0 : ℝ) : ℂ) • ((fock e).a (k, 0) * (Am e i)ᴴ + (Am e i)ᴴ * (fock e).a (k, 0)) +
      ((u1 : ℝ) : ℂ) • ((fock e).a (k, 1) * (Am e i)ᴴ + (Am e i)ᴴ * (fock e).a (k, 1)) := by
    unfold Am
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    abel
  rw [e1, h0, h1, smul_zero, smul_zero, add_zero]

lemma Pm_conj (X : Op N) (i : S) (κ : ℂ) (hXA : X * Am e i + Am e i * X = 0)
    (hXAd : X * (Am e i)ᴴ + (Am e i)ᴴ * X = κ • 1) :
    Pm e i * X * Pm e i = X - (2 * κ) • Am e i :=
  refl_conj (Am e i) X κ (Am_sq e i) (Am_car e i) hXA hXAd

lemma Pm_sq (i : S) : Pm e i * Pm e i = 1 := by
  have hA2 := Am_sq e i
  have hAA := Am_car e i
  have hAd2 : (Am e i)ᴴ * (Am e i)ᴴ = 0 := by
    have := congrArg conjTranspose hA2
    rwa [conjTranspose_mul, conjTranspose_zero] at this
  have h2 : ((Am e i)ᴴ * Am e i) * ((Am e i)ᴴ * Am e i) = (Am e i)ᴴ * Am e i := by
    have hAAd : Am e i * (Am e i)ᴴ = 1 - (Am e i)ᴴ * Am e i := by rw [← hAA]; abel
    calc ((Am e i)ᴴ * Am e i) * ((Am e i)ᴴ * Am e i) = (Am e i)ᴴ * (Am e i * (Am e i)ᴴ) * Am e i := by
          simp only [mul_assoc]
      _ = _ := by
          rw [hAAd]
          simp only [mul_sub, sub_mul, mul_one, ← mul_assoc, hAd2, zero_mul, sub_zero]
  unfold Pm
  calc (1 - 2 * ((Am e i)ᴴ * Am e i)) * (1 - 2 * ((Am e i)ᴴ * Am e i))
      = 1 - 4 * ((Am e i)ᴴ * Am e i) + 4 * (((Am e i)ᴴ * Am e i) * ((Am e i)ᴴ * Am e i)) := by
        noncomm_ring
    _ = 1 := by rw [h2]; noncomm_ring

lemma Pm_adj (i : S) : (Pm e i)ᴴ = Pm e i := by
  unfold Pm
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  congr 1
  rw [show (2 : Op N)ᴴ = 2 by
    rw [show (2 : Op N) = 1 + 1 by norm_num, conjTranspose_add, conjTranspose_one]]
  have : Commute ((Am e i)ᴴ * Am e i) (2 : Op N) := by
    rw [show (2 : Op N) = 1 + 1 by norm_num]
    exact (Commute.one_right _).add_right (Commute.one_right _)
  exact this.eq

end Hadamard

section Wprod

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ} (e : S × Fin 2 ≃ Fin N)

/-- The product of the site reflections. -/
noncomputable def Wp (L : List S) : Op N := (L.map (Pm e)).prod

/-- The reversed product of the site reflections. -/
noncomputable def Wr (L : List S) : Op N := (L.reverse.map (Pm e)).prod

lemma Wp_cons (i : S) (L : List S) : Wp e (i :: L) = Pm e i * Wp e L := by simp [Wp]

lemma Wr_cons (i : S) (L : List S) : Wr e (i :: L) = Wr e L * Pm e i := by
  simp [Wr, List.reverse_cons, List.map_append, List.prod_append]

lemma Wp_Wr (L : List S) : Wp e L * Wr e L = 1 := by
  induction L with
  | nil => simp [Wp, Wr]
  | cons i L ih =>
    rw [Wp_cons, Wr_cons]
    calc Pm e i * Wp e L * (Wr e L * Pm e i) = Pm e i * (Wp e L * Wr e L) * Pm e i := by
          simp only [mul_assoc]
      _ = 1 := by rw [ih, mul_one, Pm_sq]

lemma Wr_Wp (L : List S) : Wr e L * Wp e L = 1 := by
  induction L with
  | nil => simp [Wp, Wr]
  | cons i L ih =>
    rw [Wp_cons, Wr_cons]
    calc Wr e L * Pm e i * (Pm e i * Wp e L) = Wr e L * (Pm e i * Pm e i) * Wp e L := by
          simp only [mul_assoc]
      _ = 1 := by rw [Pm_sq, mul_one, ih]

lemma Wp_adj (L : List S) : (Wp e L)ᴴ = Wr e L := by
  induction L with
  | nil => simp [Wp, Wr]
  | cons i L ih => rw [Wp_cons, Wr_cons, conjTranspose_mul, ih, Pm_adj]

/-- The reflection coefficient of a mode. -/
noncomputable def kap (x : S × Fin 2) : ℂ := if x.2 = 0 then ((u0 : ℝ) : ℂ) else ((u1 : ℝ) : ℂ)

lemma Pm_a_self (x : S × Fin 2) :
    Pm e x.1 * (fock e).a x * Pm e x.1 = (fock e).a x - (2 * kap x) • Am e x.1 := by
  apply Pm_conj e _ _ _ (a_Am e x x.1)
  rw [a_Amd]
  congr 1
  unfold kap
  by_cases h : x.2 = 0
  · have hx : x = (x.1, 0) := Prod.ext rfl h
    rw [if_pos hx, if_pos h]
  · have h1 : x.2 = 1 := by have := x.2.isLt; omega
    have hx1 : x = (x.1, 1) := Prod.ext rfl h1
    have hx0 : ¬ x = (x.1, 0) := fun hh => h (congrArg Prod.snd hh)
    rw [if_neg hx0, if_pos hx1, if_neg h]

lemma Pm_a_ne (x : S × Fin 2) (j : S) (h : x.1 ≠ j) :
    Pm e j * (fock e).a x * Pm e j = (fock e).a x := by
  have := Pm_conj e _ j 0 (a_Am e x j) (by
    rw [a_Amd, if_neg (fun hh => h (congrArg Prod.fst hh)),
      if_neg (fun hh => h (congrArg Prod.fst hh))])
  rw [this, mul_zero, zero_smul, sub_zero]

lemma Pm_Am_ne (k j : S) (h : k ≠ j) : Pm e j * Am e k * Pm e j = Am e k := by
  have := Pm_conj e _ j 0 (Am_Am e k j h) (by rw [Am_Amd e k j h, zero_smul])
  rw [this, mul_zero, zero_smul, sub_zero]

lemma Wp_conj (L : List S) (hL : L.Nodup) (x : S × Fin 2) :
    Wp e L * (fock e).a x * Wr e L =
      if x.1 ∈ L then (fock e).a x - (2 * kap x) • Am e x.1 else (fock e).a x := by
  induction L with
  | nil => simp [Wp, Wr]
  | cons j L ih =>
    rw [List.nodup_cons] at hL
    have e1 : Wp e (j :: L) * (fock e).a x * Wr e (j :: L) =
        Pm e j * (Wp e L * (fock e).a x * Wr e L) * Pm e j := by
      rw [Wp_cons, Wr_cons]
      simp only [mul_assoc]
    rw [e1, ih hL.2]
    by_cases hxj : x.1 = j
    · have hxL : x.1 ∉ L := by rw [hxj]; exact hL.1
      rw [if_neg hxL, if_pos (by rw [hxj]; exact List.mem_cons_self), ← hxj]
      exact Pm_a_self e x
    · by_cases hxL : x.1 ∈ L
      · rw [if_pos hxL, if_pos (List.mem_cons_of_mem _ hxL), mul_sub, sub_mul, mul_smul_comm,
          smul_mul_assoc, Pm_a_ne e x j hxj, Pm_Am_ne e x.1 j hxj]
      · rw [if_neg hxL, if_neg (by
          intro hh
          rcases List.mem_cons.mp hh with h1 | h1
          · exact hxj h1
          · exact hxL h1)]
        exact Pm_a_ne e x j hxj

/-- The list of all sites. -/
noncomputable def sites (S : Type*) [Fintype S] : List S := (Finset.univ : Finset S).toList

lemma sites_nodup : (sites S).Nodup := Finset.nodup_toList _

lemma mem_sites (i : S) : i ∈ sites S := by simp [sites]

lemma W_conj0 (i : S) :
    Wp e (sites S) * (fock e).a (i, 0) * Wr e (sites S) =
      ((Real.sqrt 2)⁻¹ : ℂ) • ((fock e).a (i, 0) + (fock e).a (i, 1)) := by
  rw [Wp_conj e _ sites_nodup, if_pos (mem_sites _)]
  unfold kap Am
  simp only [if_true]
  obtain ⟨_, h1, h2, _⟩ := u_facts
  have c1 : (1 : ℂ) - 2 * ((u0 : ℝ) : ℂ) * ((u0 : ℝ) : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) h1
    push_cast at this
    rw [← this]
    ring
  have c2 : -(2 * ((u0 : ℝ) : ℂ) * ((u1 : ℝ) : ℂ)) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) h2
    push_cast at this
    rw [← this]
  rw [show ((Real.sqrt 2)⁻¹ : ℂ) • ((fock e).a (i, 0) + (fock e).a (i, 1)) =
      ((1 : ℂ) - 2 * ((u0 : ℝ) : ℂ) * ((u0 : ℝ) : ℂ)) • (fock e).a (i, 0) +
        (-(2 * ((u0 : ℝ) : ℂ) * ((u1 : ℝ) : ℂ))) • (fock e).a (i, 1) by
    rw [c1, c2]; module]
  module

lemma W_conj1 (i : S) :
    Wp e (sites S) * (fock e).a (i, 1) * Wr e (sites S) =
      ((Real.sqrt 2)⁻¹ : ℂ) • ((fock e).a (i, 0) - (fock e).a (i, 1)) := by
  rw [Wp_conj e _ sites_nodup, if_pos (mem_sites _)]
  unfold kap Am
  simp only [Fin.isValue, one_ne_zero, if_false]
  obtain ⟨_, _, h2, h3⟩ := u_facts
  have c2 : -(2 * ((u0 : ℝ) : ℂ) * ((u1 : ℝ) : ℂ)) = ((Real.sqrt 2)⁻¹ : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) h2
    push_cast at this
    rw [← this]
  have c3 : (1 : ℂ) - 2 * ((u1 : ℝ) : ℂ) * ((u1 : ℝ) : ℂ) = -((Real.sqrt 2)⁻¹ : ℂ) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) h3
    push_cast at this
    rw [← this]
    ring
  rw [show ((Real.sqrt 2)⁻¹ : ℂ) • ((fock e).a (i, 0) - (fock e).a (i, 1)) =
      (-(2 * ((u0 : ℝ) : ℂ) * ((u1 : ℝ) : ℂ))) • (fock e).a (i, 0) +
        ((1 : ℂ) - 2 * ((u1 : ℝ) : ℂ) * ((u1 : ℝ) : ℂ)) • (fock e).a (i, 1) by
    rw [c2, c3]; module]
  module

end Wprod

section Pseudo

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ} (e : S × Fin 2 ≃ Fin N)

/-- Flip the down modes. -/
def fld : S × Fin 2 → Bool := fun x => decide (x.2 = 1)

/-- The pseudospin unitary `𝒱 𝒲 𝒱`. -/
noncomputable def Uq : Op N := Uop e fld * Wp e (sites S) * Uop e fld

lemma Uq_adj : (Uq e)ᴴ = (Uop e fld)ᴴ * Wr e (sites S) * (Uop e fld)ᴴ := by
  rw [Uq, conjTranspose_mul, conjTranspose_mul, Wp_adj, mul_assoc]

lemma Uq_mul_adj : Uq e * (Uq e)ᴴ = 1 := by
  rw [Uq_adj, Uq]
  calc Uop e fld * Wp e (sites S) * Uop e fld * ((Uop e fld)ᴴ * Wr e (sites S) * (Uop e fld)ᴴ)
      = Uop e fld * (Wp e (sites S) * (Uop e fld * (Uop e fld)ᴴ) * Wr e (sites S)) *
          (Uop e fld)ᴴ := by simp only [mul_assoc]
    _ = 1 := by rw [Uop_mul_adj, mul_one, Wp_Wr, mul_one, Uop_mul_adj]

lemma adj_mul_Uq : (Uq e)ᴴ * Uq e = 1 := by
  rw [Uq_adj, Uq]
  calc (Uop e fld)ᴴ * Wr e (sites S) * (Uop e fld)ᴴ * (Uop e fld * Wp e (sites S) * Uop e fld)
      = (Uop e fld)ᴴ * (Wr e (sites S) * ((Uop e fld)ᴴ * Uop e fld) * Wp e (sites S)) *
          Uop e fld := by simp only [mul_assoc]
    _ = 1 := by rw [adj_mul_Uop, mul_one, Wr_Wp, mul_one, adj_mul_Uop]

lemma conj_adj (M X : Op N) : (M * X * Mᴴ)ᴴ = M * Xᴴ * Mᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]

lemma V_a (y : S × Fin 2) :
    Uop e fld * (fock e).a y * (Uop e fld)ᴴ = if y.2 = 1 then (fock e).c y else (fock e).a y := by
  rw [fock_a, Uop_conj]
  unfold particleHole fld
  simp only [decide_eq_true_eq]
  rfl

lemma V_c (y : S × Fin 2) :
    Uop e fld * (fock e).c y * (Uop e fld)ᴴ = if y.2 = 1 then (fock e).a y else (fock e).c y := by
  rw [← a_adj, ← conj_adj, V_a]
  split_ifs
  · exact c_adj e y
  · exact a_adj e y

lemma W_c1 (i : S) :
    Wp e (sites S) * (fock e).c (i, 1) * Wr e (sites S) =
      ((Real.sqrt 2)⁻¹ : ℂ) • ((fock e).c (i, 0) - (fock e).c (i, 1)) := by
  have hWr : (Wr e (sites S))ᴴ = Wp e (sites S) := by rw [← Wp_adj, conjTranspose_conjTranspose]
  calc Wp e (sites S) * (fock e).c (i, 1) * Wr e (sites S)
      = (Wp e (sites S) * (fock e).a (i, 1) * Wr e (sites S))ᴴ := by
        rw [conjTranspose_mul, conjTranspose_mul, a_adj, hWr, Wp_adj, mul_assoc]
    _ = _ := by
        rw [W_conj1, conjTranspose_smul, conjTranspose_sub, a_adj, a_adj, star_inv₀,
          Complex.star_def, Complex.conj_ofReal]

lemma rr : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

lemma star_r : star ((Real.sqrt 2)⁻¹ : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

lemma Uq_conj (x : S × Fin 2) : Uq e * annAt e x * (Uq e)ᴴ = pseudospin e x := by
  have e1 : Uq e * annAt e x * (Uq e)ᴴ = Uop e fld * (Wp e (sites S) *
      (Uop e fld * (fock e).a x * (Uop e fld)ᴴ) * Wr e (sites S)) * (Uop e fld)ᴴ := by
    rw [Uq_adj, Uq, fock_a]
    simp only [mul_assoc]
  rw [e1, V_a]
  unfold pseudospin
  by_cases hx : x.2 = 0
  · have hx' : ¬ x.2 = 1 := by rw [hx]; decide
    rw [if_neg hx', if_pos hx]
    have hx0 : x = (x.1, 0) := Prod.ext rfl hx
    rw [hx0, W_conj0]
    simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul]
    rw [V_a, V_a]
    simp
    rfl
  · have hx1 : x.2 = 1 := by have := x.2.isLt; omega
    rw [if_pos hx1, if_neg hx]
    have hx' : x = (x.1, 1) := Prod.ext rfl hx1
    rw [hx', W_c1]
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
    rw [V_c, V_c]
    simp
    rfl

lemma Uq_implements : Implements e (Uq e) (pseudospin e) := by
  refine ⟨?_, fun x => Uq_conj e x⟩
  rw [IsUnitaryOp, Unitary.mem_iff]
  exact ⟨adj_mul_Uq e, Uq_mul_adj e⟩

lemma Uqadj_mem : (Uq e)ᴴ ∈ unitary (Op N) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
  exact ⟨Uq_mul_adj e, adj_mul_Uq e⟩

/-- Conjugation by the pseudospin unitary. -/
noncomputable def phq : Op N ≃⋆ₐ[ℂ] Op N :=
  Unitary.conjStarAlgAut ℂ (Op N) ⟨(Uq e)ᴴ, Uqadj_mem e⟩

lemma phq_apply (X : Op N) : phq e X = (Uq e)ᴴ * X * Uq e := by
  simp only [phq, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_conjTranspose]

lemma phq_ps (x : S × Fin 2) : phq e (pseudospin e x) = (fock e).a x := by
  rw [phq_apply, ← Uq_conj]
  calc (Uq e)ᴴ * (Uq e * annAt e x * (Uq e)ᴴ) * Uq e
      = ((Uq e)ᴴ * Uq e) * annAt e x * ((Uq e)ᴴ * Uq e) := by simp only [mul_assoc]
    _ = (fock e).a x := by rw [adj_mul_Uq, one_mul, mul_one]; rfl

lemma phq_a0 (i : S) : phq e ((fock e).a (i, 0)) =
    ((Real.sqrt 2)⁻¹ : ℂ) • ((fock e).a (i, 0) + (fock e).c (i, 1)) := by
  have hid : (fock e).a (i, 0) = ((Real.sqrt 2)⁻¹ : ℂ) • (pseudospin e (i, 0) + (pseudospin e (i, 1))ᴴ) := by
    unfold pseudospin
    simp only [Fin.isValue, if_true, one_ne_zero, if_false, conjTranspose_smul, conjTranspose_sub,
      star_r, ← fock_a, ← fock_c, c_adj, a_adj, smul_add, smul_smul, rr]
    module
  conv_lhs => rw [hid]
  rw [map_smul, map_add, ← star_eq_conjTranspose, map_star, phq_ps, phq_ps]
  simp only [star_eq_conjTranspose, a_adj]

lemma phq_a1 (i : S) : phq e ((fock e).a (i, 1)) =
    ((Real.sqrt 2)⁻¹ : ℂ) • ((fock e).c (i, 0) - (fock e).a (i, 1)) := by
  have hid : (fock e).a (i, 1) = ((Real.sqrt 2)⁻¹ : ℂ) • ((pseudospin e (i, 0))ᴴ - pseudospin e (i, 1)) := by
    unfold pseudospin
    simp only [Fin.isValue, if_true, one_ne_zero, if_false, conjTranspose_smul, conjTranspose_add,
      star_r, ← fock_a, ← fock_c, c_adj, a_adj, smul_sub, smul_smul, rr]
    module
  conv_lhs => rw [hid]
  rw [map_smul, map_sub, ← star_eq_conjTranspose, map_star, phq_ps, phq_ps]
  simp only [star_eq_conjTranspose, a_adj]

lemma phq_c0 (i : S) : phq e ((fock e).c (i, 0)) =
    ((Real.sqrt 2)⁻¹ : ℂ) • ((fock e).c (i, 0) + (fock e).a (i, 1)) := by
  calc phq e ((fock e).c (i, 0)) = phq e (star ((fock e).a (i, 0))) := by
        rw [star_eq_conjTranspose, a_adj]
    _ = star (phq e ((fock e).a (i, 0))) := map_star _ _
    _ = _ := by
        rw [phq_a0, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_add, star_r, a_adj,
          c_adj]

lemma phq_c1 (i : S) : phq e ((fock e).c (i, 1)) =
    ((Real.sqrt 2)⁻¹ : ℂ) • ((fock e).a (i, 0) - (fock e).c (i, 1)) := by
  calc phq e ((fock e).c (i, 1)) = phq e (star ((fock e).a (i, 1))) := by
        rw [star_eq_conjTranspose, a_adj]
    _ = star (phq e ((fock e).a (i, 1))) := map_star _ _
    _ = _ := by
        rw [phq_a1, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_sub, star_r, a_adj,
          c_adj]

end Pseudo

section Onsite

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ} (e : S × Fin 2 ≃ Fin N)

lemma ne01 (i : S) : ((i, 0) : S × Fin 2) ≠ (i, 1) := by
  intro h
  have := congrArg Prod.snd h
  simp at this

lemma phq_n0 (i : S) : phq e ((fock e).n (i, 0)) = ((1 : ℂ) / 2) •
    (((fock e).c (i, 0) + (fock e).a (i, 1)) * ((fock e).a (i, 0) + (fock e).c (i, 1))) := by
  show phq e ((fock e).c (i, 0) * (fock e).a (i, 0)) = _
  rw [map_mul, phq_c0, phq_a0, smul_mul_smul_comm, rr]

lemma phq_n1 (i : S) : phq e ((fock e).n (i, 1)) = ((1 : ℂ) / 2) •
    (((fock e).a (i, 0) - (fock e).c (i, 1)) * ((fock e).c (i, 0) - (fock e).a (i, 1))) := by
  show phq e ((fock e).c (i, 1) * (fock e).a (i, 1)) = _
  rw [map_mul, phq_c1, phq_a1, smul_mul_smul_comm, rr]

/-- The on-site pair operator. -/
noncomputable def Qp (i : S) : Op N :=
  (fock e).c (i, 0) * (fock e).c (i, 1) + (fock e).a (i, 1) * (fock e).a (i, 0)

lemma phq_sum (i : S) : phq e ((fock e).n (i, 0)) + phq e ((fock e).n (i, 1)) - 1 = Qp e i := by
  rw [phq_n0, phq_n1]
  unfold Qp
  simp only [mul_add, add_mul, mul_sub, sub_mul]
  rw [(fock e).ac_self (i, 0), (fock e).ac_self (i, 1), (fock e).cc' (i, 1) (i, 0),
    (fock e).aa' (i, 0) (i, 1)]
  module

lemma phq_diff (i : S) : phq e ((fock e).n (i, 0)) - phq e ((fock e).n (i, 1)) =
    (fock e).n (i, 0) - (fock e).n (i, 1) := by
  rw [phq_n0, phq_n1]
  unfold Fermi.n
  simp only [mul_add, add_mul, mul_sub, sub_mul]
  rw [(fock e).ac_self (i, 0), (fock e).ac_self (i, 1), (fock e).cc' (i, 1) (i, 0),
    (fock e).aa' (i, 0) (i, 1)]
  module

lemma Qp_sq (i : S) : Qp e i * Qp e i =
    ((fock e).n (i, 0) + (fock e).n (i, 1) - 1) * ((fock e).n (i, 0) + (fock e).n (i, 1) - 1) := by
  have h1 : (fock e).c (i, 0) * (fock e).c (i, 1) * ((fock e).c (i, 0) * (fock e).c (i, 1)) = 0 := by
    rw [mul_assoc, ← mul_assoc ((fock e).c (i, 1)), (fock e).cc' (i, 1) (i, 0), neg_mul, mul_assoc,
      (fock e).c_sq, mul_zero, neg_zero, mul_zero]
  have h2 : (fock e).a (i, 1) * (fock e).a (i, 0) * ((fock e).a (i, 1) * (fock e).a (i, 0)) = 0 := by
    rw [mul_assoc, ← mul_assoc ((fock e).a (i, 0)), (fock e).aa' (i, 0) (i, 1), neg_mul, mul_assoc,
      (fock e).a_sq, mul_zero, neg_zero, mul_zero]
  have h3 : (fock e).c (i, 0) * (fock e).c (i, 1) * ((fock e).a (i, 1) * (fock e).a (i, 0)) =
      (fock e).n (i, 1) * (fock e).n (i, 0) := by
    calc _ = (fock e).c (i, 0) * (fock e).n (i, 1) * (fock e).a (i, 0) := by
          unfold Fermi.n; simp only [mul_assoc]
      _ = (fock e).n (i, 1) * (fock e).c (i, 0) * (fock e).a (i, 0) := by
          rw [(fock e).n_c_ne (ne01 i).symm]
      _ = _ := by unfold Fermi.n; simp only [mul_assoc]
  have h4 : (fock e).a (i, 1) * (fock e).a (i, 0) * ((fock e).c (i, 0) * (fock e).c (i, 1)) =
      (1 - (fock e).n (i, 0)) * (1 - (fock e).n (i, 1)) := by
    calc _ = (fock e).a (i, 1) * ((fock e).a (i, 0) * (fock e).c (i, 0)) * (fock e).c (i, 1) := by
          simp only [mul_assoc]
      _ = (fock e).a (i, 1) * (1 - (fock e).n (i, 0)) * (fock e).c (i, 1) := by
          rw [(fock e).ac_self]; rfl
      _ = (1 - (fock e).n (i, 0)) * ((fock e).a (i, 1) * (fock e).c (i, 1)) := by
          rw [mul_sub, sub_mul, mul_one, ← (fock e).n_a_ne (ne01 i)]
          simp only [sub_mul, mul_assoc, one_mul]
      _ = _ := by rw [(fock e).ac_self]; rfl
  have hc : Commute ((fock e).n (i, 0)) ((fock e).n (i, 1)) := (fock e).n_comm _ _
  have hi0 := (fock e).n_idem (i, 0)
  have hi1 := (fock e).n_idem (i, 1)
  unfold Qp
  rw [add_mul, mul_add, mul_add, h1, h2, h3, h4]
  calc 0 + (fock e).n (i, 1) * (fock e).n (i, 0) +
      ((1 - (fock e).n (i, 0)) * (1 - (fock e).n (i, 1)) + 0)
      = 1 - (fock e).n (i, 0) - (fock e).n (i, 1) + (fock e).n (i, 0) * (fock e).n (i, 1) +
          (fock e).n (i, 1) * (fock e).n (i, 0) := by noncomm_ring
    _ = 1 - (fock e).n (i, 0) - (fock e).n (i, 1) + 2 * ((fock e).n (i, 0) * (fock e).n (i, 1)) := by
        rw [← hc.eq]
        noncomm_ring
    _ = _ := by
        have : ((fock e).n (i, 0) + (fock e).n (i, 1) - 1) * ((fock e).n (i, 0) + (fock e).n (i, 1) - 1) =
            (fock e).n (i, 0) * (fock e).n (i, 0) + (fock e).n (i, 0) * (fock e).n (i, 1) +
            (fock e).n (i, 1) * (fock e).n (i, 0) + (fock e).n (i, 1) * (fock e).n (i, 1) -
            2 * (fock e).n (i, 0) - 2 * (fock e).n (i, 1) + 1 := by noncomm_ring
        rw [this, hi0, hi1, ← hc.eq]
        noncomm_ring

lemma half_prod (x y : Op N) (hxy : x * y = y * x) :
    (x - ((1 : ℂ) / 2) • 1) * (y - ((1 : ℂ) / 2) • 1) =
      ((1 : ℂ) / 4) • ((x + y - 1) * (x + y - 1) - (x - y) * (x - y)) := by
  have e1 : (x + y - 1) * (x + y - 1) - (x - y) * (x - y) =
      x * y + x * y + x * y + x * y - (x + x) - (y + y) + 1 := by
    calc _ = x * y + y * x + x * y + y * x - x - x - y - y + 1 := by noncomm_ring
      _ = _ := by rw [← hxy]; abel
  rw [e1]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
  module

lemma phq_onsite (i : S) : phq e (hubbardOnsite e i) = hubbardOnsite e i := by
  unfold hubbardOnsite
  have hn0 : numAt e (i, 0) = (fock e).n (i, 0) := (fock_n e _).symm
  have hn1 : numAt e (i, 1) = (fock e).n (i, 1) := (fock_n e _).symm
  rw [hn0, hn1, half_prod _ _ ((fock e).n_comm _ _).eq]
  rw [map_smul, map_sub, map_mul, map_mul, map_sub, map_sub, map_add, map_one, phq_sum, phq_diff,
    Qp_sq]

end Onsite

section Hop

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ} (e : S × Fin 2 ≃ Fin N)

lemma phq_Qp (i : S) : phq e (Qp e i) = (fock e).n (i, 0) + (fock e).n (i, 1) - 1 := by
  unfold Qp Fermi.n
  rw [map_add, map_mul, map_mul, phq_c0, phq_c1, phq_a1, phq_a0, smul_mul_smul_comm,
    smul_mul_smul_comm, rr]
  simp only [mul_add, add_mul, mul_sub, sub_mul]
  rw [(fock e).ac_self (i, 1)]
  module

lemma part1 (i : S) :
    (pseudospin e (i, 0))ᴴ * pseudospin e (i, 0) + (pseudospin e (i, 1))ᴴ * pseudospin e (i, 1) =
      creAt e (i, 0) * creAt e (i, 1) + annAt e (i, 1) * annAt e (i, 0) + 1 := by
  unfold pseudospin
  simp only [Fin.isValue, if_true, one_ne_zero, if_false, conjTranspose_smul, conjTranspose_add,
    conjTranspose_sub, star_r, ← fock_a, ← fock_c, c_adj, a_adj, smul_mul_smul_comm, rr]
  simp only [mul_add, add_mul, mul_sub, sub_mul]
  rw [(fock e).ac_self (i, 0), (fock e).ac_self (i, 1), (fock e).cc' (i, 1) (i, 0),
    (fock e).aa' (i, 0) (i, 1)]
  module

/-- The pairing matrix of the transformed hopping, in the labels. -/
def Btq (t : Matrix (S × Fin 2) (S × Fin 2) ℂ) (x y : S × Fin 2) : ℂ :=
  if x.2 = 0 ∧ y.2 = 0 then t (x.1, 0) (y.1, 1)
  else if x.2 = 0 ∧ y.2 = 1 then t (x.1, 0) (y.1, 0)
  else if x.2 = 1 ∧ y.2 = 0 then -t (y.1, 0) (x.1, 0)
  else star (t (x.1, 0) (y.1, 1))

/-- The pairing matrix of the transformed hopping. -/
def Bq (t : Matrix (S × Fin 2) (S × Fin 2) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun p q => Btq t (e.symm p) (e.symm q)

lemma Bq_antisymm (t : Matrix (S × Fin 2) (S × Fin 2) ℂ)
    (hB : ∀ i j, t (j, 0) (i, 1) = -t (i, 0) (j, 1)) : (Bq e t)ᵀ = -(Bq e t) := by
  ext p q
  rw [transpose_apply, Matrix.neg_apply]
  simp only [Bq, Btq, Matrix.of_apply]
  have hf : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  rcases hf (e.symm p).2 with h3 | h3 <;> rcases hf (e.symm q).2 with h4 | h4
  · simp only [h3, h4, and_self, if_true]
    exact hB _ _
  · simp [h3, h4]
  · simp [h3, h4]
  · simp only [h3, h4, Fin.isValue, one_ne_zero, and_false, false_and, if_false]
    rw [hB, star_neg]

end Hop

section HopId

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ} (e : S × Fin 2 ≃ Fin N)
  (t : Matrix (S × Fin 2) (S × Fin 2) ℂ)

/-- The number-conserving terms, first half. -/
noncomputable def Pt (i j : S) : Op N :=
  t (i, 0) (j, 0) • ((fock e).c (i, 0) * (fock e).a (j, 0)) +
  t (i, 0) (j, 0) • ((fock e).a (i, 1) * (fock e).c (j, 1)) -
  t (i, 0) (j, 1) • ((fock e).c (i, 0) * (fock e).a (j, 1)) -
  star (t (i, 0) (j, 1)) • ((fock e).a (i, 0) * (fock e).c (j, 1))

/-- The number-conserving terms, second half. -/
noncomputable def Qt (i j : S) : Op N :=
  star (t (i, 0) (j, 0)) • ((fock e).a (i, 0) * (fock e).c (j, 0)) +
  star (t (i, 0) (j, 0)) • ((fock e).c (i, 1) * (fock e).a (j, 1)) +
  t (i, 0) (j, 1) • ((fock e).a (i, 1) * (fock e).c (j, 0)) +
  star (t (i, 0) (j, 1)) • ((fock e).c (i, 1) * (fock e).a (j, 0))

lemma PQ_sum (hH : ∀ x y, t y x = star (t x y)) (hB : ∀ i j, t (j, 0) (i, 1) = -t (i, 0) (j, 1)) :
    ∑ i, ∑ j, (Pt e t i j + Qt e t i j) = ((2 : ℂ) * ∑ i, t (i, 0) (i, 0)) • (1 : Op N) := by
  have hsplit : ∑ i, ∑ j, (Pt e t i j + Qt e t i j) =
      ∑ i, ∑ j, (Pt e t i j + Qt e t j i) := by
    simp only [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [hsplit]
  have hterm : ∀ i j, Pt e t i j + Qt e t j i =
      (if i = j then (2 : ℂ) * t (i, 0) (i, 0) else 0) • (1 : Op N) := by
    intro i j
    unfold Pt Qt
    have h1 : star (t (j, 0) (i, 0)) = t (i, 0) (j, 0) := by rw [hH (i, 0) (j, 0), star_star]
    have h2 : t (j, 0) (i, 1) = -t (i, 0) (j, 1) := hB i j
    have h3 : star (t (j, 0) (i, 1)) = -star (t (i, 0) (j, 1)) := by rw [hB i j, star_neg]
    rw [h1, h3, h2]
    have c1 := (fock e).ac (j, 0) (i, 0)
    have c2 := (fock e).ac (i, 1) (j, 1)
    have c3 := (fock e).ac (j, 1) (i, 0)
    have c4 := (fock e).ac (i, 0) (j, 1)
    have n3 : ((j, 1) : S × Fin 2) ≠ (i, 0) := fun h => by have := congrArg Prod.snd h; simp at this
    have n4 : ((i, 0) : S × Fin 2) ≠ (j, 1) := fun h => by have := congrArg Prod.snd h; simp at this
    rw [if_neg n3] at c3
    rw [if_neg n4] at c4
    have e1 : t (i, 0) (j, 0) • ((fock e).c (i, 0) * (fock e).a (j, 0)) +
        t (i, 0) (j, 0) • ((fock e).a (i, 1) * (fock e).c (j, 1)) -
        t (i, 0) (j, 1) • ((fock e).c (i, 0) * (fock e).a (j, 1)) -
        star (t (i, 0) (j, 1)) • ((fock e).a (i, 0) * (fock e).c (j, 1)) +
        (t (i, 0) (j, 0) • ((fock e).a (j, 0) * (fock e).c (i, 0)) +
          t (i, 0) (j, 0) • ((fock e).c (j, 1) * (fock e).a (i, 1)) +
          -t (i, 0) (j, 1) • ((fock e).a (j, 1) * (fock e).c (i, 0)) +
          -star (t (i, 0) (j, 1)) • ((fock e).c (j, 1) * (fock e).a (i, 0))) =
        t (i, 0) (j, 0) • ((fock e).a (j, 0) * (fock e).c (i, 0) + (fock e).c (i, 0) * (fock e).a (j, 0)) +
        t (i, 0) (j, 0) • ((fock e).a (i, 1) * (fock e).c (j, 1) + (fock e).c (j, 1) * (fock e).a (i, 1)) -
        t (i, 0) (j, 1) • ((fock e).a (j, 1) * (fock e).c (i, 0) + (fock e).c (i, 0) * (fock e).a (j, 1)) -
        star (t (i, 0) (j, 1)) • ((fock e).a (i, 0) * (fock e).c (j, 1) +
          (fock e).c (j, 1) * (fock e).a (i, 0)) := by
      module
    rw [e1, c1, c2, c3, c4]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, smul_zero, sub_zero]
      rw [← add_smul]
      congr 1
      ring
    · have hp0 : ¬ ((j, 0) : S × Fin 2) = (i, 0) := fun h => hij (congrArg Prod.fst h).symm
      have hp1 : ¬ ((i, 1) : S × Fin 2) = (j, 1) := fun h => hij (congrArg Prod.fst h)
      rw [if_neg hp0, if_neg hp1, if_neg hij]
      simp
  simp only [hterm, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_smul, Finset.mul_sum]

end HopId

section HopId2

variable {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ} (e : S × Fin 2 ≃ Fin N)
  (t : Matrix (S × Fin 2) (S × Fin 2) ℂ)

lemma LR (hα : ∀ i j, t (i, 1) (j, 1) = star (t (i, 0) (j, 0)))
    (hβ : ∀ i j, t (i, 1) (j, 0) = -star (t (i, 0) (j, 1)))
    (hH : ∀ x y, t y x = star (t x y)) (i j : S) :
    ∑ σ : Fin 2, ∑ τ : Fin 2, t (i, σ) (j, τ) • (phq e ((fock e).c (i, σ)) * phq e ((fock e).a (j, τ))) =
      ((1 : ℂ) / 2) • ∑ σ : Fin 2, ∑ τ : Fin 2, (Btq t (i, σ) (j, τ) • ((fock e).c (i, σ) * (fock e).c (j, τ)) +
        star (Btq t (i, σ) (j, τ)) • ((fock e).a (j, τ) * (fock e).a (i, σ))) +
      ((1 : ℂ) / 2) • (Pt e t i j + Qt e t i j) := by
  simp only [Fin.sum_univ_two, phq_c0, phq_c1, phq_a0, phq_a1, smul_mul_smul_comm, rr, Btq,
    Fin.isValue, and_self, if_true, one_ne_zero, zero_ne_one, and_false, false_and, if_false,
    true_and, and_true]
  rw [hα i j, hβ i j, hH (i, 0) (j, 0), star_neg, star_star, star_star,
    (fock e).aa' (j, 0) (i, 0), (fock e).aa' (j, 1) (i, 0), (fock e).aa' (j, 0) (i, 1),
    (fock e).aa' (j, 1) (i, 1)]
  unfold Pt Qt
  simp only [mul_add, add_mul, mul_sub, sub_mul]
  module

lemma hop_id (hα : ∀ i j, t (i, 1) (j, 1) = star (t (i, 0) (j, 0)))
    (hβ : ∀ i j, t (i, 1) (j, 0) = -star (t (i, 0) (j, 1)))
    (hH : ∀ x y, t y x = star (t x y)) (hB : ∀ i j, t (j, 0) (i, 1) = -t (i, 0) (j, 1)) :
    ∑ x, ∑ y, t x y • (phq e ((fock e).c x) * phq e ((fock e).a y)) =
      H0 0 (Bq e t) + (∑ i, t (i, 0) (i, 0)) • (1 : Op N) := by
  have hA : ∑ x, ∑ y, t x y • (phq e ((fock e).c x) * phq e ((fock e).a y)) =
      ∑ i, ∑ j, ∑ σ : Fin 2, ∑ τ : Fin 2,
        t (i, σ) (j, τ) • (phq e ((fock e).c (i, σ)) * phq e ((fock e).a (j, τ))) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hC : H0 0 (Bq e t) = ((1 : ℂ) / 2) • ∑ i, ∑ j, ∑ σ : Fin 2, ∑ τ : Fin 2,
      (Btq t (i, σ) (j, τ) • ((fock e).c (i, σ) * (fock e).c (j, τ)) +
        star (Btq t (i, σ) (j, τ)) • ((fock e).a (j, τ) * (fock e).a (i, σ))) := by
    unfold H0
    simp only [Matrix.zero_apply, zero_smul, Finset.sum_const_zero, zero_add]
    congr 1
    have hre : ∀ f : Fin N → Fin N → Op N, ∑ p, ∑ q, f p q = ∑ x, ∑ y, f (e x) (e y) := by
      intro f
      rw [← Equiv.sum_comp e]
      exact Finset.sum_congr rfl (fun x _ => (Equiv.sum_comp e _).symm)
    rw [hre, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun σ _ =>
      Finset.sum_congr rfl (fun τ _ => ?_)))
    simp only [Bq, Matrix.of_apply, Equiv.symm_apply_apply]
    rfl
  rw [hA, hC]
  simp only [LR e t hα hβ hH, Finset.sum_add_distrib, ← Finset.smul_sum]
  have hPQ := PQ_sum e t hH hB
  simp only [Finset.sum_add_distrib] at hPQ
  rw [hPQ, smul_smul]
  congr 1
  rw [← mul_assoc]
  norm_num

end HopId2

end A8ZF

open A8Eq3 A8T1 A8ZF in
/-- **Section 1.2, attractive Hubbard model in a pairing field** (Eqs. (6)–(9)). -/
theorem solution {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (e : S × Fin 2 ≃ Fin N) (t : Matrix (S × Fin 2) (S × Fin 2) ℂ) (ht : t.IsHermitian)
    (hTR : (timeRevJ S)ᵀ * t * timeRevJ S = t.map star) (U : S → ℝ) :
    (∀ i : S, (pseudospin e (i, 0))ᴴ * pseudospin e (i, 0) + (pseudospin e (i, 1))ᴴ * pseudospin e (i, 1) =
      creAt e (i, 0) * creAt e (i, 1) + annAt e (i, 1) * annAt e (i, 0) + 1) ∧
    (∃ 𝒰 : Op N, Implements e 𝒰 (pseudospin e) ∧
      ∃ d : LYHam N, d.A = 0 ∧ ∃ c c' : ℝ,
        𝒰ᴴ * hubbardAttractive e t U * 𝒰 = d.H + (c : ℂ) • 1 ∧
        𝒰ᴴ * pairField e * 𝒰 = totalNum N + (c' : ℂ) • 1) ∧
    (∀ β : ℝ, 0 < β → ∀ h : ℂ,
      partitionFn β (hubbardAttractive e t U) (pairField e) h = 0 → h.re = 0) := by
  -- time reversal and hermiticity, entrywise
  have hH : ∀ x y, t y x = star (t x y) := fun x y => (ht.apply y x).symm
  have hα : ∀ i j, t (i, 1) (j, 1) = star (t (i, 0) (j, 0)) := by
    intro i j
    have := congrFun (congrFun hTR (i, 0)) (j, 0)
    simp [timeRevJ, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] at this
    exact this
  have hβ : ∀ i j, t (i, 1) (j, 0) = -star (t (i, 0) (j, 1)) := by
    intro i j
    have := congrFun (congrFun hTR (i, 0)) (j, 1)
    simp [timeRevJ, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply] at this
    have h2 : star (t (i, 0) (j, 1)) = (starRingEnd ℂ) (t (i, 0) (j, 1)) := rfl
    rw [h2, ← this, neg_neg]
  have hB : ∀ i j, t (j, 0) (i, 1) = -t (i, 0) (j, 1) := by
    intro i j
    rw [hH (i, 1) (j, 0), hβ i j, star_neg, star_star]
  have hud : ∀ i : S, e (i, 0) ≠ e (i, 1) := by
    intro i h
    have := congrArg Prod.snd (e.injective h)
    simp at this
  set K := Fintype.card (S × Fin 2) with hK
  set eK : S × Fin 2 ≃ Fin K := Fintype.equivFin (S × Fin 2) with heK
  let qp : S → QOp N := fun i => ⟨true, basisVec (e (i, 0)), basisVec (e (i, 1)), basisVec_norm _,
    basisVec_norm _, basisVec_orth (hud i)⟩
  let qm : S → QOp N := fun i => ⟨false, basisVec (e (i, 0)), basisVec (e (i, 1)), basisVec_norm _,
    basisVec_norm _, basisVec_orth (hud i)⟩
  let U' : Fin K → ℝ := fun k => |U (eK.symm k).1| / 4
  let r : Fin K → QOp N := fun k => if (eK.symm k).2 = 0 then qp (eK.symm k).1 else qm (eK.symm k).1
  let s : Fin K → QOp N := fun k => if (eK.symm k).2 = 0 then qm (eK.symm k).1 else qp (eK.symm k).1
  let d : LYHam N := ⟨0, Bq e t, K, U', r, s, PosSemidef.zero, Bq_antisymm e t hB,
    fun k => by positivity⟩
  set c : ℝ := (∑ i, t (i, 0) (i, 0)).re + ∑ i, |U i| / 4 with hc
  set c' : ℝ := -(Fintype.card S : ℝ) with hc'
  have hn : ∀ x, numAt e x = (fock e).n x := fun x => (fock_n e x).symm
  have hHam : (Uq e)ᴴ * hubbardAttractive e t U * Uq e = d.H + (c : ℂ) • 1 := by
    rw [← phq_apply]
    have hL : phq e (hubbardAttractive e t U) = H0 0 (Bq e t) + (∑ i, t (i, 0) (i, 0)) • (1 : Op N) -
        ∑ i, ((|U i| : ℝ) : ℂ) • (((fock e).n (i, 0) - (1 / 2 : ℂ) • 1) *
          ((fock e).n (i, 1) - (1 / 2 : ℂ) • 1)) := by
      unfold hubbardAttractive
      rw [map_sub, map_sum, map_sum]
      simp only [map_smul, map_sum, map_mul, phq_onsite]
      rw [← hop_id e t hα hβ hH hB]
      unfold hubbardOnsite
      simp only [hn]
      rfl
    rw [hL]
    have hV : Vint U' r s =
        -(∑ i, ((|U i| : ℝ) : ℂ) • (((fock e).n (i, 0) - (1 / 2 : ℂ) • 1) * ((fock e).n (i, 1) - (1 / 2 : ℂ) • 1))) -
          ((∑ i, |U i| / 4 : ℝ) : ℂ) • (1 : Op N) := by
      have hsite : ∀ i : S,
          -((((|U i| / 4 : ℝ)) : ℂ) • (qop 1 (basisVec (e (i, 0))) (basisVec (e (i, 1))) *
              qop (-1) (basisVec (e (i, 0))) (basisVec (e (i, 1))) +
            qop 1 (basisVec (e (i, 0))) (basisVec (e (i, 1))) *
              qop (-1) (basisVec (e (i, 0))) (basisVec (e (i, 1)))) +
          (((|U i| / 4 : ℝ)) : ℂ) • (qop (-1) (basisVec (e (i, 0))) (basisVec (e (i, 1))) *
              qop 1 (basisVec (e (i, 0))) (basisVec (e (i, 1))) +
            qop (-1) (basisVec (e (i, 0))) (basisVec (e (i, 1))) *
              qop 1 (basisVec (e (i, 0))) (basisVec (e (i, 1))))) =
          -(((|U i| : ℝ) : ℂ) • (((fock e).n (i, 0) - (1 / 2 : ℂ) • 1) *
            ((fock e).n (i, 1) - (1 / 2 : ℂ) • 1))) - ((|U i| / 4 : ℝ) : ℂ) • (1 : Op N) := by
        intro i
        have hp := pair_core (basisVec (e (i, 0))) (basisVec (e (i, 1))) (basisVec_norm _)
          (basisVec_norm _) (basisVec_orth (hud i)) (|U i| / 4)
        have hnum : ∀ x, num N (e x) = (fock e).n x := fun x => (fock_n e x).symm
        rw [numV_basisVec, numV_basisVec, hnum, hnum] at hp
        calc _ = (-2 * ((|U i| / 4 : ℝ) : ℂ)) • (qop 1 (basisVec (e (i, 0))) (basisVec (e (i, 1))) *
                qop (-1) (basisVec (e (i, 0))) (basisVec (e (i, 1))) +
              qop (-1) (basisVec (e (i, 0))) (basisVec (e (i, 1))) *
                qop 1 (basisVec (e (i, 0))) (basisVec (e (i, 1)))) := by module
          _ = _ := hp
          _ = _ := by push_cast; module
      unfold Vint
      rw [← Equiv.sum_comp eK, Fintype.sum_prod_type]
      simp only [U', r, s, Equiv.symm_apply_apply, Fin.sum_univ_two, Fin.isValue, if_true,
        show ((1 : Fin 2) = 0) = False by decide, if_false, QOp.op, QOp.sign, qp, qm,
        Bool.false_eq_true, qop_adj, qop_adj']
      rw [← Finset.sum_neg_distrib]
      simp only [hsite, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_smul]
      push_cast
      rfl
    have htr : (∑ i, t (i, 0) (i, 0) : ℂ) = (((∑ i, t (i, 0) (i, 0)).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      simp only [Complex.ofReal_im]
      rw [Complex.im_sum]
      apply Finset.sum_eq_zero
      intro i _
      have h1 := hH (i, 0) (i, 0)
      have h2 := congrArg Complex.im h1
      simp only [Complex.star_def, Complex.conj_im] at h2
      linarith
    rw [show d.H = H0 0 (Bq e t) + Vint U' r s from rfl, hV, hc]
    push_cast
    rw [htr]
    module
  have hField : (Uq e)ᴴ * pairField e * Uq e = totalNum N + (c' : ℂ) • 1 := by
    rw [← phq_apply]
    have h1 : pairField e = ∑ i, Qp e i := rfl
    have h2 : totalNum N = ∑ i, ((fock e).n (i, 0) + (fock e).n (i, 1)) := by
      unfold totalNum
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hn, ← hn]
      rfl
    have h3 : ∑ i, ((fock e).n (i, 0) + (fock e).n (i, 1) - 1) =
        ∑ i, ((fock e).n (i, 0) + (fock e).n (i, 1)) - ∑ _i : S, (1 : Op N) := Finset.sum_sub_distrib ..
    rw [h1, map_sum]
    simp only [phq_Qp]
    rw [h3, h2, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, hc']
    push_cast
    rw [neg_smul, sub_eq_add_neg]
  refine ⟨fun i => part1 e i, ⟨Uq e, Uq_implements e, d, rfl, c, c', hHam, hField⟩, ?_⟩
  -- zeros
  intro β hβ h hz
  have hU1 : Uq e * (Uq e)ᴴ = 1 := Uq_mul_adj e
  have hU2 : (Uq e)ᴴ * Uq e = 1 := adj_mul_Uq e
  have hUunit : IsUnit (Uq e) := ⟨⟨Uq e, (Uq e)ᴴ, hU1, hU2⟩, rfl⟩
  have hback : ∀ X Y : Op N, (Uq e)ᴴ * X * Uq e = Y → X = Uq e * Y * (Uq e)ᴴ := by
    intro X Y hXY
    rw [← hXY]
    calc X = (Uq e * (Uq e)ᴴ) * X * (Uq e * (Uq e)ᴴ) := by rw [hU1, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hH := hback _ _ hHam
  have hZ := hback _ _ hField
  have hsum : -(β : ℂ) • (hubbardAttractive e t U + h • pairField e) =
      Uq e * (-(β : ℂ) • (d.H + h • totalNum N) +
        (-(β : ℂ) * ((c : ℂ) + h * c')) • (1 : Op N)) * (Uq e)⁻¹ := by
    rw [Matrix.inv_eq_right_inv hU1, hH, hZ]
    have e1 : Uq e * (d.H + (c : ℂ) • 1) * (Uq e)ᴴ +
        h • (Uq e * (totalNum N + (c' : ℂ) • 1) * (Uq e)ᴴ) =
        Uq e * ((d.H + (c : ℂ) • 1) + h • (totalNum N + (c' : ℂ) • 1)) * (Uq e)ᴴ := by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    rw [e1, ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    module
  have hscal : ∀ μ : ℂ, NormedSpace.exp (μ • (1 : Op N)) = Complex.exp μ • (1 : Op N) := by
    intro μ
    have h1 : μ • (1 : Op N) = Matrix.diagonal (fun _ => μ) := by
      ext i j
      simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [h1, Matrix.exp_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
    ext i j
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  have key : partitionFn β (hubbardAttractive e t U) (pairField e) h =
      Complex.exp (-(β : ℂ) * ((c : ℂ) + h * c')) * partitionFn β d.H (totalNum N) h := by
    unfold partitionFn
    rw [hsum, Matrix.exp_conj _ _ hUunit, Matrix.trace_mul_cycle, Matrix.inv_eq_right_inv hU1, hU2,
      one_mul, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _), hscal,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  rw [key] at hz
  have hz' : partitionFn β d.H (totalNum N) h = 0 := by
    rcases mul_eq_zero.mp hz with h1 | h1
    · exact absurd h1 (Complex.exp_ne_zero _)
    · exact h1
  exact (theorem_2 d β hβ).2 rfl h hz'
