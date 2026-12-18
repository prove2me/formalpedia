-- Prove2me | solution 1 for MittenQLDPC.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:54:26.455486+00:00
-- url     : https://prove2.me/submissions/b646e4d1-50d1-4928-a345-d2bbb55948fc

import Mathlib
import Definitions.hex_f9.hex_9f.Def_MittenQLDPC_MittenCode
import Definitions.hex_60.hex_07.Def_MittenQLDPC_MagicInjection

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace MagicPortProof

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

lemma GA_add_self (a : GA G) : a + a = 0 := by
  ext g
  simp [zmod2_add_self]

lemma GA_eq_of_add_eq_zero {a b : GA G} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simp only [add_assoc, GA_add_self, add_zero, zero_add] at this
  exact this

lemma star_coeff (b : GA G) (x : G) : (star b).coeff x = b.coeff x⁻¹ := by
  show (MonoidAlgebra.mapDomain (fun g : G => g⁻¹) b).coeff x = b.coeff x⁻¹
  unfold MonoidAlgebra.mapDomain
  rw [MonoidAlgebra.coeff_ofCoeff]
  conv_lhs => rw [show x = (x⁻¹)⁻¹ by simp]
  exact Finsupp.mapDomain_apply inv_injective _ _

lemma mul_coeff (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff h * y.coeff (h⁻¹ * g) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype]
  intro h
  simp

lemma ofBin_coeff (f : G → ZMod 2) (g : G) : (ofBin f).coeff g = f g := by
  simp [ofBin]

lemma star_one' : star (1 : GA G) = 1 := by
  show MonoidAlgebra.mapDomain (fun g : G => g⁻¹) 1 = 1
  rw [MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single, inv_one]

lemma star_zero' : star (0 : GA G) = 0 := by
  show MonoidAlgebra.mapDomain (fun g : G => g⁻¹) 0 = 0
  ext g
  simp [MonoidAlgebra.mapDomain]

lemma right_cancel_b {b : GA G} (hb : IsUnit (Rrep b)) {z : GA G} (hz : z * b = 0) : z = 0 := by
  have hv : (fun h => z.coeff h) ᵥ* Rrep b = 0 := by
    funext g
    have := congrArg (fun p : GA G => p.coeff g) hz
    simp only [mul_coeff, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    simp only [vecMul, dotProduct, Rrep, Pi.zero_apply]
    exact this
  obtain ⟨u, hu⟩ := hb
  have : (fun h => z.coeff h) = 0 := by
    have e : (fun h => z.coeff h) = ((fun h => z.coeff h) ᵥ* Rrep b) ᵥ* (↑u⁻¹ : Matrix G G (ZMod 2)) := by
      rw [vecMul_vecMul, ← hu, Units.mul_inv, vecMul_one]
    rw [e, hv, zero_vecMul]
  ext g
  have := congrFun this g
  simpa using this

/-- `ℕ`-indexed extension (by zero) of a matrix with `Fin k` rows. -/
def ext {k : ℕ} {n : Type*} (M : Matrix (Fin k) n (GA G)) (m : ℕ) (c : n) : GA G :=
  if h : m < k then M ⟨m, h⟩ c else 0

lemma ext_fin {k : ℕ} {n : Type*} (M : Matrix (Fin k) n (GA G)) (i : Fin k) (c : n) :
    ext M i.val c = M i c := by
  simp [ext, i.isLt]

lemma ext_ge {k : ℕ} {n : Type*} (M : Matrix (Fin k) n (GA G)) (m : ℕ) (hm : k ≤ m) (c : n) :
    ext M m c = 0 := by
  simp [ext, not_lt.mpr hm]

lemma repMat_mul {d : ℕ} {n : Type*} (V : Matrix (Fin d) n (GA G)) (k : Fin (d - 1)) (c : n) :
    ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * V) k c =
      ext V k.val c + ext V (k.val + 1) c := by
  have hk := k.isLt
  rw [mul_apply]
  have e : ∀ i : Fin d, repMat (G := G) d k i * V i c =
      (if i.val = k.val then ext V i.val c else 0) +
      (if i.val = k.val + 1 then ext V i.val c else 0) := by
    intro i
    rw [ext_fin]
    simp only [repMat]
    by_cases h1 : i.val = k.val
    · have h2 : ¬ i.val = k.val + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : i.val = k.val + 1
      · simp [h1, h2]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun m => if m = k.val then ext V m c else 0) d,
    Fin.sum_univ_eq_sum_range (fun m => if m = k.val + 1 then ext V m c else 0) d]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
  have h1 : k.val ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  have h2 : k.val + 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
  simp [h1, h2]

lemma conjT_repMat_mul {d : ℕ} {n : Type*} (M : Matrix (Fin (d - 1)) n (GA G)) (i : Fin d)
    (c : n) :
    (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * M) i c =
      ext M i.val c + (if 0 < i.val then ext M (i.val - 1) c else 0) := by
  have hi := i.isLt
  rw [mul_apply]
  have e : ∀ k : Fin (d - 1), conjT (repMat (G := G) d) i k * M k c =
      (if k.val = i.val then ext M k.val c else 0) +
      (if k.val + 1 = i.val then ext M k.val c else 0) := by
    intro k
    rw [ext_fin]
    simp only [conjT, repMat]
    by_cases h1 : i.val = k.val
    · have h2 : ¬ i.val = k.val + 1 := by omega
      have h3 : ¬ k.val + 1 = i.val := by omega
      have h4 : k.val = i.val := h1.symm
      rw [if_pos (Or.inl h1), if_pos h4, if_neg h3, star_one', one_mul, add_zero]
    · by_cases h2 : i.val = k.val + 1
      · have h3 : k.val + 1 = i.val := h2.symm
        have h4 : ¬ k.val = i.val := fun h => h1 h.symm
        rw [if_pos (Or.inr h2), if_neg h4, if_pos h3, star_one', one_mul, zero_add]
      · have h3 : ¬ k.val + 1 = i.val := fun h => h2 h.symm
        have h4 : ¬ k.val = i.val := fun h => h1 h.symm
        have h5 : ¬ (i.val = k.val ∨ i.val = k.val + 1) := by omega
        rw [if_neg h5, if_neg h4, if_neg h3, star_zero', zero_mul, add_zero]
  rw [Finset.sum_congr rfl (fun k _ => e k), Finset.sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun m => if m = i.val then ext M m c else 0) (d - 1),
    Fin.sum_univ_eq_sum_range (fun m => if m + 1 = i.val then ext M m c else 0) (d - 1)]
  rw [Finset.sum_ite_eq']
  congr 1
  · split_ifs with h
    · rfl
    · rw [ext_ge M _ (by simpa using h)]
  · by_cases h0 : 0 < i.val
    · have e2 : ∀ m ∈ Finset.range (d - 1), (if m + 1 = i.val then ext M m c else 0) =
          (if m = i.val - 1 then ext M m c else 0) := by
        intro m _
        by_cases hm : m = i.val - 1
        · have : m + 1 = i.val := by omega
          rw [if_pos this, if_pos hm]
        · have : ¬ m + 1 = i.val := by omega
          rw [if_neg this, if_neg hm]
      rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq']
      have : i.val - 1 ∈ Finset.range (d - 1) := Finset.mem_range.mpr (by omega)
      simp [this, h0]
    · rw [if_neg h0]
      apply Finset.sum_eq_zero
      intro m _
      have : ¬ m + 1 = i.val := by omega
      simp [this]

lemma sum_ext_range {k : ℕ} {n : Type*} (M : Matrix (Fin k) n (GA G)) (c : n) (N : ℕ)
    (hN : k ≤ N) : ∑ m ∈ Finset.range N, ext M m c = ∑ m ∈ Finset.range k, ext M m c := by
  induction N with
  | zero =>
    have : k = 0 := by omega
    subst this
    rfl
  | succ N ih =>
    by_cases h : k ≤ N
    · rw [Finset.sum_range_succ, ih h, ext_ge M N h, add_zero]
    · have : k = N + 1 := by omega
      subst this
      rfl

lemma colsum_conjT_repMat {d : ℕ} (hd : 1 ≤ d) {n : Type*} (M : Matrix (Fin (d - 1)) n (GA G))
    (c : n) : ∑ i : Fin d, (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * M) i c = 0 := by
  simp only [conjT_repMat_mul]
  rw [Fin.sum_univ_eq_sum_range (fun m => ext M m c + if 0 < m then ext M (m - 1) c else 0) d,
    Finset.sum_add_distrib]
  obtain ⟨n', rfl⟩ : ∃ n', d = n' + 1 := ⟨d - 1, by omega⟩
  rw [Finset.sum_range_succ' (fun m => if 0 < m then ext M (m - 1) c else 0)]
  simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel, lt_irrefl, if_false, add_zero]
  rw [sum_ext_range M c (n' + 1) (by omega)]
  have : n' + 1 - 1 = n' := by omega
  simp only [this]
  exact GA_add_self _

lemma qvec_inl {d : ℕ} (V : Matrix (Fin d) (Fin 2) (GA G)) (U : Matrix (Fin (d - 1)) (Fin 1) (GA G))
    (i : Fin d) (j : Fin 2) (g : G) : qvec V U (Sum.inl ((i, j), g)) = (V i j).coeff g := rfl

lemma qvec_inr {d : ℕ} (V : Matrix (Fin d) (Fin 2) (GA G)) (U : Matrix (Fin (d - 1)) (Fin 1) (GA G))
    (k : Fin (d - 1)) (l : Fin 1) (g : G) : qvec V U (Sum.inr ((k, l), g)) = (U k l).coeff g := rfl

lemma mul_row2 {r : ℕ} (T : Matrix (Fin r) (Fin 1) (GA G)) (b₀ b₁ : GA G) (m : Fin r) (j : Fin 2) :
    (T * row2 b₀ b₁) m j = T m 0 * ![b₀, b₁] j := by
  rw [mul_apply, Fin.sum_univ_one]
  rfl

lemma ext_coeff_ne {a : GA G} (h : a ≠ 0) : ∃ g, a.coeff g ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  ext g
  simp [hc g]


section L7
variable {m₁ n₁ m₂ n₂ : Type*} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]
  [DecidableEq m₁] [DecidableEq n₁] [DecidableEq m₂] [DecidableEq n₂]

lemma mul_coeff_right (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff (g * h⁻¹) * y.coeff h := by
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
  intro h
  simp

lemma coeff_fsum' {ι : Type*} (t : Finset ι) (f : ι → GA G) (g : G) :
    (∑ i ∈ t, f i).coeff g = ∑ i ∈ t, (f i).coeff g := by
  rw [MonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]

lemma one_mat_coeff {n : Type*} [DecidableEq n] (j j' : n) (x : GA G) (g : G) :
    (x * (1 : Matrix n n (GA G)) j j').coeff g = if j = j' then x.coeff g else 0 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

lemma one_mat_coeff' {n : Type*} [DecidableEq n] (j j' : n) (x : GA G) (g : G) :
    ((1 : Matrix n n (GA G)) j j' * x).coeff g = if j = j' then x.coeff g else 0 := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

lemma L7_HX_mulVec (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)) :
    lpHX A B *ᵥ qvec V U = bvec (vecM (A * V + U * B)) := by
  funext p
  obtain ⟨⟨i, j⟩, h⟩ := p
  simp only [lpHX, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, qvec, Sum.elim_inl, Sum.elim_inr, matL, matR, bvec, vecM,
    Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, coeff_fsum']
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i' _ => ?_)
    rw [Finset.sum_eq_single j]
    · rw [mul_coeff_right]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [one_mat_coeff, if_pos rfl]
    · intro j' _ hj'
      apply Finset.sum_eq_zero
      intro g _
      rw [one_mat_coeff, if_neg (Ne.symm hj'), zero_mul]
    · simp
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [mul_coeff]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [one_mat_coeff', if_pos rfl]
      simp only [conjT]
      rw [star_coeff, _root_.mul_inv_rev, inv_inv, mul_comm]
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro l _
      apply Finset.sum_eq_zero
      intro g _
      rw [one_mat_coeff', if_neg (Ne.symm hi'), zero_mul]
    · simp

lemma L7_HZ_mulVec (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)) :
    lpHZ A B *ᵥ qvec V U = bvec (vecM (V * conjT B + conjT A * U)) := by
  funext p
  obtain ⟨⟨i, l⟩, h⟩ := p
  simp only [lpHZ, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, qvec, Sum.elim_inl, Sum.elim_inr, matL, matR, bvec, vecM,
    Matrix.add_apply, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, coeff_fsum']
  congr 1
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_coeff]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [one_mat_coeff', if_pos rfl]
      simp only [conjT]
      rw [star_coeff, _root_.mul_inv_rev, inv_inv, mul_comm]
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro g _
      rw [one_mat_coeff', if_neg (Ne.symm hi'), zero_mul]
    · simp
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_eq_single l]
    · rw [mul_coeff_right]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [one_mat_coeff, if_pos rfl]
      try simp only [conjT]
    · intro l' _ hl'
      apply Finset.sum_eq_zero
      intro g _
      rw [one_mat_coeff, if_neg (Ne.symm hl'), zero_mul]
    · simp

lemma L7_vecMul_HX (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G)) (S : Matrix m₁ n₂ (GA G)) :
    bvec (vecM S) ᵥ* lpHX A B = qvec (conjT A * S) (S * conjT B) := by
  funext q
  rcases q with ⟨⟨i', j'⟩, g⟩ | ⟨⟨i', l⟩, g⟩
  · simp only [lpHX, vecMul, dotProduct, Matrix.fromCols_apply_inl, qvec, Sum.elim_inl, matL,
      bvec, vecM, Matrix.mul_apply, Matrix.kroneckerMap_apply, coeff_fsum']
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single j']
    · rw [mul_coeff_right]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [one_mat_coeff, if_pos rfl]
      simp only [conjT]
      rw [star_coeff, _root_.mul_inv_rev, inv_inv, mul_comm]
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro h _
      rw [one_mat_coeff, if_neg hj, mul_zero]
    · simp
  · simp only [lpHX, vecMul, dotProduct, Matrix.fromCols_apply_inr, qvec, Sum.elim_inr, matR,
      bvec, vecM, Matrix.mul_apply, Matrix.kroneckerMap_apply, coeff_fsum']
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i']
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [mul_coeff]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [one_mat_coeff', if_pos rfl]
      try simp only [conjT]
      try rw [mul_comm]
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      apply Finset.sum_eq_zero
      intro h _
      rw [one_mat_coeff', if_neg hi, mul_zero]
    · simp

lemma L7_vecMul_HZ (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G)) (T : Matrix n₁ m₂ (GA G)) :
    bvec (vecM T) ᵥ* lpHZ A B = qvec (T * B) (A * T) := by
  funext q
  rcases q with ⟨⟨i', j⟩, g⟩ | ⟨⟨k, l'⟩, g⟩
  · simp only [lpHZ, vecMul, dotProduct, Matrix.fromCols_apply_inl, qvec, Sum.elim_inl, matR,
      bvec, vecM, Matrix.mul_apply, Matrix.kroneckerMap_apply, coeff_fsum']
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i']
    · refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [mul_coeff]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [one_mat_coeff', if_pos rfl, mul_comm]
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro l _
      apply Finset.sum_eq_zero
      intro h _
      rw [one_mat_coeff', if_neg hi, mul_zero]
    · simp
  · simp only [lpHZ, vecMul, dotProduct, Matrix.fromCols_apply_inr, qvec, Sum.elim_inr, matL,
      bvec, vecM, Matrix.mul_apply, Matrix.kroneckerMap_apply, coeff_fsum']
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_eq_single l']
    · rw [mul_coeff_right]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      rw [one_mat_coeff, if_pos rfl]
      simp only [conjT]
      rw [star_coeff, _root_.mul_inv_rev, inv_inv, mul_comm]
    · intro l _ hl
      apply Finset.sum_eq_zero
      intro h _
      rw [one_mat_coeff, if_neg hl, mul_zero]
    · simp

lemma bvec_surj {m n : Type*} (y : (m × n) × G → ZMod 2) :
    ∃ S : Matrix m n (GA G), y = bvec (vecM S) :=
  ⟨fun i j => ofBin (fun g => y ((i, j), g)), by funext p; simp [bvec, vecM, ofBin_coeff]⟩

lemma bvec_inj {m n : Type*} {S S' : Matrix m n (GA G)} (h : bvec (vecM S) = bvec (vecM S')) :
    S = S' := by
  funext i j
  ext g
  exact congrFun h ((i, j), g)

lemma bvec_eq_zero {m n : Type*} {S : Matrix m n (GA G)} : bvec (vecM S) = 0 ↔ S = 0 := by
  constructor
  · intro h
    apply bvec_inj
    rw [h]
    funext p
    simp [bvec, vecM]
  · rintro rfl
    funext p
    simp [bvec, vecM]

lemma qvec_surj (x : LPQubit m₁ n₁ m₂ n₂ G → ZMod 2) :
    ∃ (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)), x = qvec V U := by
  obtain ⟨V, hV⟩ := bvec_surj (fun p => x (Sum.inl p))
  obtain ⟨U, hU⟩ := bvec_surj (fun p => x (Sum.inr p))
  refine ⟨V, U, ?_⟩
  funext q
  rcases q with p | p
  · exact congrFun hV p
  · exact congrFun hU p

lemma qvec_inj {V V' : Matrix n₁ n₂ (GA G)} {U U' : Matrix m₁ m₂ (GA G)}
    (h : qvec V U = qvec V' U') : V = V' ∧ U = U' := by
  constructor
  · apply bvec_inj
    funext p
    exact congrFun h (Sum.inl p)
  · apply bvec_inj
    funext p
    exact congrFun h (Sum.inr p)

lemma L7_kerX (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)) :
    lpHX A B *ᵥ qvec V U = 0 ↔ A * V + U * B = 0 := by
  rw [L7_HX_mulVec, bvec_eq_zero]

lemma L7_kerZ (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (V : Matrix n₁ n₂ (GA G)) (U : Matrix m₁ m₂ (GA G)) :
    lpHZ A B *ᵥ qvec V U = 0 ↔ V * conjT B + conjT A * U = 0 := by
  rw [L7_HZ_mulVec, bvec_eq_zero]

lemma mem_rowSpace_iff {m n : Type*} [Fintype m] [Fintype n] (H : Matrix m n (ZMod 2))
    (x : n → ZMod 2) : x ∈ rowSpace H ↔ ∃ c : m → ZMod 2, x = c ᵥ* H := by
  unfold rowSpace
  have key : ∀ c : m → ZMod 2, ∑ i, c i • H i = c ᵥ* H := fun c => (vecMul_eq_sum c H).symm
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2) (v := fun i => H i)).mp hx
    exact ⟨c, by rw [← hc, key]⟩
  · rintro ⟨c, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun (ZMod 2) (v := fun i => H i)).mpr ⟨c, key c⟩

lemma L7_rsX (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (x : LPQubit m₁ n₁ m₂ n₂ G → ZMod 2) :
    x ∈ rowSpace (lpHX A B) ↔ ∃ S : Matrix m₁ n₂ (GA G), x = qvec (conjT A * S) (S * conjT B) := by
  rw [mem_rowSpace_iff]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨S, rfl⟩ := bvec_surj c
    exact ⟨S, L7_vecMul_HX A B S⟩
  · rintro ⟨S, rfl⟩
    exact ⟨bvec (vecM S), (L7_vecMul_HX A B S).symm⟩

lemma L7_rsZ (A : Matrix m₁ n₁ (GA G)) (B : Matrix m₂ n₂ (GA G))
    (x : LPQubit m₁ n₁ m₂ n₂ G → ZMod 2) :
    x ∈ rowSpace (lpHZ A B) ↔ ∃ T : Matrix n₁ m₂ (GA G), x = qvec (T * B) (A * T) := by
  rw [mem_rowSpace_iff]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨T, rfl⟩ := bvec_surj c
    exact ⟨T, L7_vecMul_HZ A B T⟩
  · rintro ⟨T, rfl⟩
    exact ⟨bvec (vecM T), (L7_vecMul_HZ A B T).symm⟩

end L7

lemma coeff_fsum {ι : Type*} (t : Finset ι) (f : ι → GA G) (g : G) :
    (∑ i ∈ t, f i).coeff g = ∑ i ∈ t, (f i).coeff g := coeff_fsum' t f g

/-- The binary kernel equation of `R(M)` in ring form. -/
lemma matR_mulVec_gen {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n (GA G))
    (w : n → GA G) (r : m) (h : G) :
    (matR M *ᵥ bvec w) (r, h) = (∑ c, w c * star (M r c)).coeff h := by
  rw [coeff_fsum]
  simp only [mulVec, dotProduct, matR, bvec]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [mul_coeff]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  rw [star_coeff, _root_.mul_inv_rev, inv_inv, mul_comm]

lemma rowsum_V_conjT_gen {m n : Type*} [Fintype m] [Fintype n] {d : ℕ} (M : Matrix m n (GA G))
    (V : Matrix (Fin d) n (GA G)) (i : Fin d) (r : m) :
    (V * conjT M) i r = ∑ c, V i c * star (M r c) := by
  rw [mul_apply]
  rfl

/-- Every nontrivial `X̄` logical of `LP(Rep(d), M)` yields a nonzero codeword of `ker R(M)` of no
larger weight. -/
lemma xlog_codeword_gen {m₂ n₂ : Type*} [Fintype m₂] [Fintype n₂] [DecidableEq m₂] [DecidableEq n₂]
    (M : Matrix m₂ n₂ (GA G)) (d : ℕ) (hd : 1 ≤ d)
    (x : LPQubit (Fin (d - 1)) (Fin d) m₂ n₂ G → ZMod 2)
    (hx : IsXLogical (lpHX (repMat d) M) (lpHZ (repMat d) M) x) :
    ∃ v : n₂ × G → ZMod 2, matR M *ᵥ v = 0 ∧ v ≠ 0 ∧ hammingNorm v ≤ hammingNorm x := by
  obtain ⟨V, U, rfl⟩ := qvec_surj x
  have hZ := (L7_kerZ (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) M V U).mp hx.1
  have hrowEq : ∀ (i : Fin d) (r : m₂), ∑ c, V i c * star (M r c) =
      (conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * U) i r := by
    intro i r
    have := congrFun (congrFun hZ i) r
    simp only [Matrix.add_apply, Matrix.zero_apply] at this
    rw [rowsum_V_conjT_gen] at this
    exact GA_eq_of_add_eq_zero this
  let w : n₂ → GA G := fun c => ∑ i, V i c
  have hw : ∀ r, ∑ c, w c * star (M r c) = 0 := by
    intro r
    have e : ∑ c, w c * star (M r c) = ∑ i, ∑ c, V i c * star (M r c) := by
      simp only [w, Finset.sum_mul]
      exact Finset.sum_comm
    rw [e, Finset.sum_congr rfl (fun i _ => hrowEq i r)]
    exact colsum_conjT_repMat hd U r
  have hker : matR M *ᵥ bvec w = 0 := by
    funext p
    obtain ⟨r, h⟩ := p
    rw [matR_mulVec_gen, hw]
    rfl
  by_cases hw0 : ∀ c, w c = 0
  · exfalso
    let S : Matrix (Fin (d - 1)) n₂ (GA G) :=
      fun k c => ∑ l ∈ Finset.range (k.val + 1), ext V l c
    have hextS : ∀ (m : ℕ) (c : n₂), ext S m c =
        if m < d - 1 then ∑ l ∈ Finset.range (m + 1), ext V l c else 0 := by
      intro m c
      by_cases hm : m < d - 1
      · simp [ext, hm, S]
      · simp [ext, hm]
    have hwsum : ∀ c : n₂, ∑ l ∈ Finset.range d, ext V l c = 0 := by
      intro c
      rw [← Fin.sum_univ_eq_sum_range (fun l => ext V l c) d]
      have := hw0 c
      simp only [w] at this
      rw [← this]
      exact Finset.sum_congr rfl (fun i _ => ext_fin V i c)
    have hV : V = conjT (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * S := by
      funext i j
      rw [conjT_repMat_mul, hextS, ← ext_fin V i j]
      have hi := i.isLt
      by_cases hlt : i.val < d - 1
      · rw [if_pos hlt]
        by_cases h0 : 0 < i.val
        · rw [if_pos h0, hextS, if_pos (by omega), show i.val - 1 + 1 = i.val by omega,
            Finset.sum_range_succ]
          have := GA_add_self (∑ x ∈ Finset.range i.val, ext V x j)
          calc ext V i.val j = ext V i.val j + (∑ x ∈ Finset.range i.val, ext V x j +
                ∑ x ∈ Finset.range i.val, ext V x j) := by rw [this, add_zero]
            _ = _ := by abel
        · have : i.val = 0 := by omega
          rw [if_neg h0, this]
          simp
      · rw [if_neg hlt, zero_add]
        have hi' : i.val = d - 1 := by omega
        by_cases h0 : 0 < i.val
        · rw [if_pos h0, hextS, if_pos (by omega), show i.val - 1 + 1 = i.val by omega]
          have := hwsum j
          have hr : Finset.range d = Finset.range (d - 1 + 1) := by congr 1; omega
          rw [hr, Finset.sum_range_succ] at this
          rw [hi']
          exact (GA_eq_of_add_eq_zero (by rw [← this])).symm
        · rw [if_neg h0]
          have h1 : d = 1 := by omega
          have := hwsum j
          have hr : Finset.range d = Finset.range 1 := by rw [h1]
          rw [hr, Finset.sum_range_one] at this
          have h3 : i.val = 0 := by omega
          rw [h3]
          exact this
    have hU : U = S * conjT M := by
      funext k r
      have hk := k.isLt
      rw [rowsum_V_conjT_gen]
      simp only [S, Finset.sum_mul]
      rw [Finset.sum_comm]
      have e : ∀ m ∈ Finset.range (k.val + 1), ∑ c, ext V m c * star (M r c) =
          ext U m r + (if 0 < m then ext U (m - 1) r else 0) := by
        intro m hm
        have hm' : m < d := by simp at hm; omega
        have := hrowEq ⟨m, hm'⟩ r
        rw [conjT_repMat_mul] at this
        simp only at this
        rw [← this]
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [← ext_fin V ⟨m, hm'⟩ c]
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
        Finset.sum_range_succ' (fun m => if 0 < m then ext U (m - 1) r else 0)]
      simp only [Nat.succ_pos, if_true, Nat.add_sub_cancel, lt_irrefl, if_false, add_zero]
      rw [Finset.sum_range_succ, ← ext_fin U k r]
      have := GA_add_self (∑ x ∈ Finset.range k.val, ext U x r)
      calc ext U k.val r = ext U k.val r + (∑ x ∈ Finset.range k.val, ext U x r +
            ∑ x ∈ Finset.range k.val, ext U x r) := by rw [this, add_zero]
        _ = _ := by abel
    exact hx.2 ((L7_rsX _ _ _).mpr ⟨S, by rw [← hV, ← hU]⟩)
  · push_neg at hw0
    obtain ⟨c0, hc0⟩ := hw0
    refine ⟨bvec w, hker, ?_, ?_⟩
    · intro h0
      obtain ⟨g, hg⟩ := ext_coeff_ne hc0
      exact hg (congrFun h0 (c0, g))
    · unfold hammingNorm
      have hsel : ∀ q : n₂ × G, bvec w q ≠ 0 → ∃ i : Fin d, (V i q.1).coeff q.2 ≠ 0 := by
        intro q hq
        simp only [bvec, w, coeff_fsum] at hq
        obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
        exact ⟨i, hi⟩
      classical
      let f : n₂ × G → LPQubit (Fin (d - 1)) (Fin d) m₂ n₂ G := fun q =>
        if hq : bvec w q ≠ 0 then Sum.inl ((Classical.choose (hsel q hq), q.1), q.2)
        else Sum.inl ((⟨0, by omega⟩, q.1), q.2)
      have hinj : Set.InjOn f {q | bvec w q ≠ 0} := by
        intro q hq q' hq' hqq
        simp only [Set.mem_setOf_eq] at hq hq'
        simp only [f, hq, hq', ne_eq, not_false_eq_true, dif_pos, Sum.inl.injEq,
          Prod.mk.injEq] at hqq
        exact Prod.ext hqq.1.2 hqq.2
      calc (Finset.univ.filter fun q => bvec w q ≠ 0).card =
            ((Finset.univ.filter fun q => bvec w q ≠ 0).image f).card := by
              rw [Finset.card_image_of_injOn]
              intro q hq q' hq' hqq
              exact hinj (by simpa using hq) (by simpa using hq') hqq
        _ ≤ _ := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hq, ne_eq,
            not_false_eq_true, dif_pos]
          exact Classical.choose_spec (hsel q hq)

lemma star_ite (P : Prop) [Decidable P] : star (if P then (1 : GA G) else 0) = if P then 1 else 0 := by
  split_ifs
  · exact star_one'
  · exact star_zero'

lemma sum_mul_star_repMat {d : ℕ} (x : Fin d → GA G) (k : Fin (d - 1)) :
    ∑ i, x i * star ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) k i) =
      x ⟨k.val, by omega⟩ + x ⟨k.val + 1, by omega⟩ := by
  have hk := k.isLt
  have e : ∀ i : Fin d, x i * star ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) k i) =
      (if i = ⟨k.val, by omega⟩ then x i else 0) + (if i = ⟨k.val + 1, by omega⟩ then x i else 0) := by
    intro i
    simp only [repMat]
    rw [star_ite]
    by_cases h1 : i.val = k.val
    · have h1' : i = ⟨k.val, by omega⟩ := Fin.ext h1
      have h2 : ¬ i = ⟨k.val + 1, by omega⟩ := fun h => by rw [h] at h1; simp at h1
      rw [if_pos (Or.inl h1), if_pos h1', if_neg h2, mul_one, add_zero]
    · have h1' : ¬ i = ⟨k.val, by omega⟩ := fun h => h1 (by rw [h])
      by_cases h2 : i.val = k.val + 1
      · have h2' : i = ⟨k.val + 1, by omega⟩ := Fin.ext h2
        rw [if_pos (Or.inr h2), if_neg h1', if_pos h2', mul_one, zero_add]
      · have h2' : ¬ i = ⟨k.val + 1, by omega⟩ := fun h => h2 (by rw [h])
        have h5 : ¬ (i.val = k.val ∨ i.val = k.val + 1) := by omega
        rw [if_neg h5, if_neg h1', if_neg h2', mul_zero, add_zero]
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp

/-- Nonzero codewords of `ker R([Rep(d) ⊕ B ; η])` have weight at least `min(d, d_B)`. -/
lemma merge_codeword_weight (b₀ b₁ : GA G) (d : ℕ) (hd : 1 ≤ d)
    (v : (Fin d ⊕ Fin 2) × G → ZMod 2)
    (hv : matR (mergeFactor d (row2 b₀ b₁)) *ᵥ v = 0) (hv0 : v ≠ 0) :
    min (d : ℕ∞) (dR (row2 b₀ b₁)) ≤ (hammingNorm v : ℕ∞) := by
  let w : Fin d ⊕ Fin 2 → GA G := fun c => ofBin (fun g => v (c, g))
  have hbw : bvec w = v := by
    funext q
    simp [bvec, w, ofBin_coeff]
  have hrow : ∀ r, ∑ c, w c * star (mergeFactor d (row2 b₀ b₁) r c) = 0 := by
    intro r
    ext h
    rw [← matR_mulVec_gen, hbw, hv]
    rfl
  -- the three kinds of rows
  have hrep : ∀ k : Fin (d - 1), w (Sum.inl ⟨k.val, by omega⟩) + w (Sum.inl ⟨k.val + 1, by omega⟩) = 0 := by
    intro k
    have := hrow (Sum.inl (Sum.inl k))
    rw [Fintype.sum_sum_type] at this
    simp only [mergeFactor, Matrix.fromRows_apply_inl, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, star_zero', mul_zero,
      Finset.sum_const_zero, add_zero] at this
    rw [sum_mul_star_repMat (fun i => w (Sum.inl i)) k] at this
    exact this
  have hB : ∑ j, w (Sum.inr j) * star (![b₀, b₁] j) = 0 := by
    have := hrow (Sum.inl (Sum.inr 0))
    rw [Fintype.sum_sum_type] at this
    simp only [mergeFactor, Matrix.fromRows_apply_inl, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, star_zero', mul_zero,
      Finset.sum_const_zero, zero_add] at this
    exact this
  have heta : w (Sum.inl ⟨0, by omega⟩) + w (Sum.inr 0) = 0 := by
    have := hrow (Sum.inr 0)
    rw [Fintype.sum_sum_type] at this
    simp only [mergeFactor, Matrix.fromRows_apply_inr, etaRow, star_ite, mul_ite, mul_one,
      mul_zero] at this
    rw [Finset.sum_ite_eq'] at this
    have e1 : ∑ i : Fin d, (if i.val = 0 then w (Sum.inl i) else 0) = w (Sum.inl ⟨0, by omega⟩) := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
      · simp
      · intro i _ hi
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [this]
      · simp
    rw [e1] at this
    simpa using this
  -- all repetition entries are equal
  have hconst : ∀ m : ℕ, ∀ hm : m < d, w (Sum.inl ⟨m, hm⟩) = w (Sum.inl ⟨0, by omega⟩) := by
    intro m
    induction m with
    | zero => intro hm; rfl
    | succ m ih =>
      intro hm
      have := hrep ⟨m, by omega⟩
      rw [← ih (by omega)]
      exact (GA_eq_of_add_eq_zero this).symm
  by_cases h0 : w (Sum.inl ⟨0, by omega⟩) = 0
  · -- the `B` part is a nonzero codeword of `ker R(B)`
    have hinr0 : w (Sum.inr 0) = 0 := by
      rw [h0, zero_add] at heta
      exact heta
    let wB : Fin 2 → GA G := fun j => w (Sum.inr j)
    have hkerB : matR (row2 b₀ b₁) *ᵥ bvec wB = 0 := by
      funext p
      obtain ⟨l, h⟩ := p
      have hl : l = 0 := Subsingleton.elim _ _
      subst hl
      have e := matR_mulVec_gen (row2 b₀ b₁) wB 0 h
      rw [e]
      simp only [row2, wB]
      rw [hB]
      rfl
    have hwB0 : bvec wB ≠ 0 := by
      intro hz
      apply hv0
      rw [← hbw]
      funext q
      obtain ⟨c, g⟩ := q
      rcases c with i | j
      · simp only [bvec, Pi.zero_apply]
        rw [hconst i.val i.isLt, h0]
        simp
      · exact congrFun hz (j, g)
    have hwt : hammingNorm (bvec wB) ≤ hammingNorm v := by
      unfold hammingNorm
      let f : Fin 2 × G → (Fin d ⊕ Fin 2) × G := fun q => (Sum.inr q.1, q.2)
      have hf : Function.Injective f := by
        intro q q' h
        simp only [f, Prod.mk.injEq, Sum.inr.injEq] at h
        exact Prod.ext h.1 h.2
      calc _ = ((Finset.univ.filter fun q => bvec wB q ≠ 0).image f).card :=
            (Finset.card_image_of_injective _ hf).symm
        _ ≤ _ := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          rw [← hbw]
          exact hq
    have hdR : dR (row2 b₀ b₁) ≤ (hammingNorm (bvec wB) : ℕ∞) := by
      unfold dR codeDistance
      exact (iInf₂_le (bvec wB) hkerB).trans (iInf_le _ hwB0)
    exact (min_le_right _ _).trans (hdR.trans (by exact_mod_cast hwt))
  · -- every repetition coordinate is nonzero
    have hsel : ∀ i : Fin d, ∃ g, (w (Sum.inl i)).coeff g ≠ 0 := by
      intro i
      rw [show i = ⟨i.val, i.isLt⟩ from rfl, hconst i.val i.isLt]
      exact ext_coeff_ne h0
    choose gf hgf using hsel
    let f : Fin d → (Fin d ⊕ Fin 2) × G := fun i => (Sum.inl i, gf i)
    have hf : Function.Injective f := by
      intro i i' h
      simp only [f, Prod.mk.injEq, Sum.inl.injEq] at h
      exact h.1
    have : d ≤ hammingNorm v := by
      unfold hammingNorm
      calc d = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hf]; simp
        _ ≤ _ := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
          obtain ⟨i, rfl⟩ := hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          rw [← hbw]
          exact hgf i
    exact (min_le_left _ _).trans (by exact_mod_cast this)

lemma mul_row2' {ρ : Type*} (T : Matrix ρ (Fin 1) (GA G)) (b₀ b₁ : GA G) (m : ρ) (j : Fin 2) :
    (T * row2 b₀ b₁) m j = T m 0 * ![b₀, b₁] j := by
  rw [mul_apply, Fin.sum_univ_one]
  rfl

/-- Cleaning of the repetition part: a vanishing row makes it a stabilizer. -/
lemma rep_clean (b₀ b₁ : GA G) (d : ℕ) (V : Matrix (Fin d) (Fin 2) (GA G))
    (U : Matrix (Fin (d - 1)) (Fin 1) (GA G))
    (hX : (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * V + U * row2 b₀ b₁ = 0)
    (i : Fin d) (h0 : V i 0 = 0) (h1 : V i 1 = 0) :
    ∃ T : Matrix (Fin d) (Fin 1) (GA G), V = T * row2 b₀ b₁ ∧
      U = (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * T := by
  have hk : ∀ m : ℕ, m + 1 < d → ∀ j : Fin 2,
      ext V (m + 1) j = ext V m j + ext U m 0 * ![b₀, b₁] j := by
    intro m hm j
    have := congrFun (congrFun hX ⟨m, by omega⟩) j
    simp only [Matrix.add_apply, repMat_mul, mul_row2', Matrix.zero_apply] at this
    have e : ext U m 0 = U ⟨m, by omega⟩ 0 := by simp [ext, show m < d - 1 by omega]
    rw [e]
    exact GA_eq_of_add_eq_zero (by rw [← this]; abel : ext V (m + 1) j +
      (ext V m j + U ⟨m, by omega⟩ 0 * ![b₀, b₁] j) = 0)
  let s : ℕ → GA G := fun m => ∑ l ∈ Finset.range m, ext U l 0
  have hs : ∀ m : ℕ, m < d → ∀ j : Fin 2, ext V m j = ext V 0 j + s m * ![b₀, b₁] j := by
    intro m
    induction m with
    | zero => intro _ j; simp [s]
    | succ m ih =>
      intro hm j
      rw [hk m hm j, ih (by omega) j]
      simp only [s, Finset.sum_range_succ, add_mul]
      abel
  have hz : ∀ j : Fin 2, ext V i.val j = 0 := by
    intro j
    rw [ext_fin]
    fin_cases j
    · exact h0
    · exact h1
  have hV0 : ∀ j : Fin 2, ext V 0 j = s i.val * ![b₀, b₁] j := by
    intro j
    have := hs i.val i.isLt j
    rw [hz j] at this
    exact (GA_eq_of_add_eq_zero this.symm)
  let T : Matrix (Fin d) (Fin 1) (GA G) := fun m _ => s m.val + s i.val
  refine ⟨T, ?_, ?_⟩
  · funext m j
    rw [mul_row2', ← ext_fin V m j, hs m.val m.isLt j, hV0 j]
    simp only [T, add_mul]
    abel
  · funext k l
    have hl : l = 0 := Subsingleton.elim _ _
    subst hl
    rw [repMat_mul]
    have e1 : ext T k.val 0 = s k.val + s i.val := by
      simp [ext, show k.val < d by omega, T]
    have e2 : ext T (k.val + 1) 0 = s (k.val + 1) + s i.val := by
      simp [ext, show k.val + 1 < d by omega, T]
    rw [e1, e2]
    simp only [s, Finset.sum_range_succ, ext_fin]
    have h1 := GA_add_self (∑ x ∈ Finset.range k.val, ext U x 0)
    have h2 := GA_add_self (∑ x ∈ Finset.range i.val, ext U x 0)
    rw [← ext_fin U k 0]
    calc ext U k.val 0 = ext U k.val 0 + (∑ x ∈ Finset.range k.val, ext U x 0 +
          ∑ x ∈ Finset.range k.val, ext U x 0) + (∑ x ∈ Finset.range i.val, ext U x 0 +
          ∑ x ∈ Finset.range i.val, ext U x 0) := by rw [h1, h2]; simp
      _ = _ := by abel

lemma merge_mul_inl_inl {d : ℕ} {n : Type*} (M : Matrix (Fin 1) (Fin 2) (GA G))
    (X : Matrix (Fin d ⊕ Fin 2) n (GA G)) (k : Fin (d - 1)) (c : n) :
    (mergeFactor d M * X) (Sum.inl (Sum.inl k)) c =
      ((repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * X.submatrix Sum.inl id) k c := by
  rw [mul_apply, Fintype.sum_sum_type, mul_apply]
  simp [mergeFactor]

lemma merge_mul_inl_inr {d : ℕ} {n : Type*} (M : Matrix (Fin 1) (Fin 2) (GA G))
    (X : Matrix (Fin d ⊕ Fin 2) n (GA G)) (l : Fin 1) (c : n) :
    (mergeFactor d M * X) (Sum.inl (Sum.inr l)) c = (M * X.submatrix Sum.inr id) l c := by
  rw [mul_apply, Fintype.sum_sum_type, mul_apply]
  simp [mergeFactor]

lemma merge_mul_inr {d : ℕ} (hd : 1 ≤ d) {n : Type*} (M : Matrix (Fin 1) (Fin 2) (GA G))
    (X : Matrix (Fin d ⊕ Fin 2) n (GA G)) (r : Fin 1) (c : n) :
    (mergeFactor d M * X) (Sum.inr r) c = X (Sum.inl ⟨0, by omega⟩) c + X (Sum.inr 0) c := by
  rw [mul_apply, Fintype.sum_sum_type]
  simp only [mergeFactor, Matrix.fromRows_apply_inr, etaRow, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
  · simp
  · intro i _ hi
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [this]
  · simp

/-- Every nontrivial `Z̄` logical of `Merge_II` has weight at least `min(d, d_Z(LP(A, B)))`. -/
lemma zlog_merge_weight (a₀ a₁ b₀ b₁ : GA G) (hb : IsUnit (Rrep b₁)) (d : ℕ) (hd : 1 ≤ d)
    (x : LPQubit ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (Fin 1) (Fin 2) G → ZMod 2)
    (hx : IsZLogical (lpHX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁))
      (lpHZ (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁)) x) :
    min (d : ℕ∞) (lpDZ (row2 a₀ a₁) (row2 b₀ b₁)) ≤ (hammingNorm x : ℕ∞) := by
  classical
  obtain ⟨V, U, rfl⟩ := qvec_surj x
  have hX := (L7_kerX (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁) V U).mp hx.1
  let Vrep : Matrix (Fin d) (Fin 2) (GA G) := V.submatrix Sum.inl id
  let Urep : Matrix (Fin (d - 1)) (Fin 1) (GA G) := U.submatrix (fun k => Sum.inl (Sum.inl k)) id
  let VA : Matrix (Fin 2) (Fin 2) (GA G) := V.submatrix Sum.inr id
  let UA : Matrix (Fin 1) (Fin 1) (GA G) := U.submatrix (fun l => Sum.inl (Sum.inr l)) id
  have hrep : (repMat d : Matrix (Fin (d - 1)) (Fin d) (GA G)) * Vrep + Urep * row2 b₀ b₁ = 0 := by
    funext k j
    have := congrFun (congrFun hX (Sum.inl (Sum.inl k))) j
    simp only [Matrix.add_apply, Matrix.zero_apply, merge_mul_inl_inl, mul_row2'] at this
    simp only [Matrix.add_apply, Matrix.zero_apply, mul_row2']
    exact this
  have hA : row2 a₀ a₁ * VA + UA * row2 b₀ b₁ = 0 := by
    funext l j
    have := congrFun (congrFun hX (Sum.inl (Sum.inr l))) j
    simp only [Matrix.add_apply, Matrix.zero_apply, merge_mul_inl_inr, mul_row2'] at this
    simp only [Matrix.add_apply, Matrix.zero_apply, mul_row2']
    exact this
  have heta : ∀ j : Fin 2, V (Sum.inl ⟨0, by omega⟩) j + V (Sum.inr 0) j +
      U (Sum.inr 0) 0 * ![b₀, b₁] j = 0 := by
    intro j
    have := congrFun (congrFun hX (Sum.inr 0)) j
    simp only [Matrix.add_apply, Matrix.zero_apply, merge_mul_inr hd, mul_row2'] at this
    exact this
  by_cases hall : ∀ i : Fin d, Vrep i 0 ≠ 0 ∨ Vrep i 1 ≠ 0
  · -- all repetition rows are nonzero: weight at least `d`
    have hsel : ∀ i : Fin d, ∃ j : Fin 2, ∃ g : G, (V (Sum.inl i) j).coeff g ≠ 0 := by
      intro i
      rcases hall i with h | h
      · obtain ⟨g, hg⟩ := ext_coeff_ne h
        exact ⟨0, g, hg⟩
      · obtain ⟨g, hg⟩ := ext_coeff_ne h
        exact ⟨1, g, hg⟩
    choose jf gf hjg using hsel
    let f : Fin d → LPQubit ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (Fin 1) (Fin 2) G :=
      fun i => Sum.inl ((Sum.inl i, jf i), gf i)
    have hinj : Function.Injective f := by
      intro i i' h
      simp only [f, Sum.inl.injEq, Prod.mk.injEq] at h
      exact h.1.1
    have : d ≤ hammingNorm (qvec V U) := by
      unfold hammingNorm
      calc d = (Finset.univ.image f).card := by
            rw [Finset.card_image_of_injective _ hinj]; simp
        _ ≤ _ := by
          apply Finset.card_le_card
          intro q hq
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at hq
          obtain ⟨i, rfl⟩ := hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          exact hjg i
    exact (min_le_left _ _).trans (by exact_mod_cast this)
  · push_neg at hall
    obtain ⟨i, hi0, hi1⟩ := hall
    obtain ⟨Trep, hVrep, hUrep⟩ := rep_clean b₀ b₁ d Vrep Urep hrep i hi0 hi1
    -- the processor part is a nontrivial logical of `LP(A, B)`
    have hlogA : IsZLogical (lpHX (row2 a₀ a₁) (row2 b₀ b₁)) (lpHZ (row2 a₀ a₁) (row2 b₀ b₁))
        (qvec VA UA) := by
      refine ⟨(L7_kerX _ _ VA UA).mpr hA, ?_⟩
      intro hmem
      obtain ⟨t, ht⟩ := (L7_rsZ _ _ _).mp hmem
      obtain ⟨hVA, hUA⟩ := qvec_inj ht
      let T : Matrix (Fin d ⊕ Fin 2) (Fin 1) (GA G) := fun c l => Sum.elim (fun i => Trep i l) (fun a => t a l) c
      have hTrep : T.submatrix Sum.inl id = Trep := by funext i l; rfl
      have hTA : T.submatrix Sum.inr id = t := by funext a l; rfl
      have hV : V = T * row2 b₀ b₁ := by
        funext c j
        rcases c with i' | a
        · have := congrFun (congrFun hVrep i') j
          rw [mul_row2'] at this
          rw [mul_row2']
          exact this
        · have := congrFun (congrFun hVA a) j
          rw [mul_row2'] at this
          rw [mul_row2']
          exact this
      have hU : U = mergeFactor d (row2 a₀ a₁) * T := by
        funext r l
        have hl : l = 0 := Subsingleton.elim _ _
        subst hl
        rcases r with (k | l') | r'
        · rw [merge_mul_inl_inl, hTrep]
          exact congrFun (congrFun hUrep k) 0
        · rw [merge_mul_inl_inr, hTA]
          exact congrFun (congrFun hUA l') 0
        · have hr : r' = 0 := Subsingleton.elim _ _
          subst hr
          rw [merge_mul_inr hd]
          have h1 := heta 1
          have e1 : V (Sum.inl ⟨0, by omega⟩) 1 = T (Sum.inl ⟨0, by omega⟩) 0 * b₁ := by
            rw [hV, mul_row2']; rfl
          have e2 : V (Sum.inr 0) 1 = T (Sum.inr 0) 0 * b₁ := by
            rw [hV, mul_row2']; rfl
          have hb1 : ![b₀, b₁] 1 = b₁ := rfl
          rw [e1, e2, hb1, ← add_mul, ← add_mul] at h1
          have := right_cancel_b hb h1
          exact (GA_eq_of_add_eq_zero (by rw [← this])).symm
      exact hx.2 ((L7_rsZ _ _ _).mpr ⟨T, by rw [← hV, ← hU]⟩)
    have hwt : hammingNorm (qvec VA UA) ≤ hammingNorm (qvec V U) := by
      unfold hammingNorm
      let f : LPQubit (Fin 1) (Fin 2) (Fin 1) (Fin 2) G →
          LPQubit ((Fin (d - 1) ⊕ Fin 1) ⊕ Fin 1) (Fin d ⊕ Fin 2) (Fin 1) (Fin 2) G := fun q =>
        match q with
        | Sum.inl ((a, j), g) => Sum.inl ((Sum.inr a, j), g)
        | Sum.inr ((l, l'), g) => Sum.inr ((Sum.inl (Sum.inr l), l'), g)
      have hf : Function.Injective f := by
        intro q q' h
        rcases q with ⟨⟨a, j⟩, g⟩ | ⟨⟨l, l'⟩, g⟩ <;> rcases q' with ⟨⟨a', j'⟩, g'⟩ | ⟨⟨k, k'⟩, g'⟩ <;>
          simp_all [f]
      calc _ = ((Finset.univ.filter fun q => qvec VA UA q ≠ 0).image f).card :=
            (Finset.card_image_of_injective _ hf).symm
        _ ≤ _ := by
          apply Finset.card_le_card
          intro p hp
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases q with ⟨⟨a, j⟩, g⟩ | ⟨⟨l, l'⟩, g⟩
          · exact hq
          · exact hq
    have hDZ : lpDZ (row2 a₀ a₁) (row2 b₀ b₁) ≤ (hammingNorm (qvec VA UA) : ℕ∞) := by
      unfold lpDZ zDistance
      exact iInf₂_le _ hlogA
    exact (min_le_right _ _).trans (hDZ.trans (by exact_mod_cast hwt))

end MagicPortProof

open MagicPortProof in
theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a₀ a₁ b₀ b₁ : GA G) (hM : IsMittenCode a₀ a₁ b₀ b₁) (d : ℕ) (hd : 1 ≤ d) :
    min (d : ℕ∞) (dR (row2 b₀ b₁)) ≤ lpDX (repMat d) (mergeFactor d (row2 b₀ b₁)) ∧
    min (d : ℕ∞) (lpDZ (row2 a₀ a₁) (row2 b₀ b₁)) ≤
      lpDZ (mergeFactor d (row2 a₀ a₁)) (row2 b₀ b₁) := by
  have hb : IsUnit (Rrep b₁) := hM.1.2.2.2
  constructor
  · unfold lpDX xDistance
    refine le_iInf₂ fun x hx => ?_
    obtain ⟨v, hv, hv0, hw⟩ := xlog_codeword_gen (mergeFactor d (row2 b₀ b₁)) d hd x hx
    exact (merge_codeword_weight b₀ b₁ d hd v hv hv0).trans (by exact_mod_cast hw)
  · unfold lpDZ zDistance
    refine le_iInf₂ fun x hx => ?_
    exact zlog_merge_weight a₀ a₁ b₀ b₁ hb d hd x hx
