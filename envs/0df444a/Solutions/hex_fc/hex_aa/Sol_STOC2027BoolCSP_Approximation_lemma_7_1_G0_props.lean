-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.lemma_7_1_G0_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:54:21.013867+00:00
-- url     : https://prove2.me/submissions/5298a24c-fa70-4203-924a-975b7657bb6f

import Mathlib
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_d5.hex_97.Def_STOC2027BoolCSP_Approximation_InteriorPoint


open Matrix STOC2027BoolCSP.Approximation

namespace G0P

variable {k : ℕ} (C : ConjInstance k)

lemma ipCol_zero (c : Fin C.M) : ipCol C c 0 = 1 / (2 * ((k : ℚ) + 1)) := by
  simp [ipCol]

lemma ipCol_succ (c : Fin C.M) (i : Fin C.n) :
    ipCol C c i.succ = 1 / (2 * ((k : ℚ) + 1)) *
      ∑ j : Fin k, if (C.clause c).vars j = i then sgnQ ((C.clause c).sign j) else 0 := by
  simp [ipCol, Fin.succ_ne_zero, Fin.succ_inj]

lemma ipCol_var (c : Fin C.M) (j : Fin k) :
    ipCol C c ((C.clause c).vars j).succ = 1 / (2 * ((k : ℚ) + 1)) * sgnQ ((C.clause c).sign j) := by
  rw [ipCol_succ]
  congr 1
  have : ∀ j' : Fin k, ((C.clause c).vars j' = (C.clause c).vars j) ↔ j' = j :=
    fun j' => (C.clause c).vars_inj.eq_iff
  simp only [this]
  simp

lemma sum_ipCol_mul (c : Fin C.M) (v : Fin (C.n + 1) → ℚ) :
    ∑ x, ipCol C c x * v x = 1 / (2 * ((k : ℚ) + 1)) *
      (v 0 + ∑ j : Fin k, sgnQ ((C.clause c).sign j) * v ((C.clause c).vars j).succ) := by
  rw [Fin.sum_univ_succ, ipCol_zero]
  set t : ℚ := 1 / (2 * ((k : ℚ) + 1))
  have h : ∀ i : Fin C.n, ipCol C c i.succ * v i.succ =
      t * ∑ j : Fin k, (if (C.clause c).vars j = i then
        sgnQ ((C.clause c).sign j) * v i.succ else 0) := by
    intro i
    rw [ipCol_succ, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [h, ← Finset.mul_sum]
  rw [Finset.sum_comm, mul_add]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq]
  simp

lemma sgnQ_sq (b : Bool) : sgnQ b * sgnQ b = 1 := by cases b <;> simp [sgnQ]

lemma sum_ipCol_sq (c : Fin C.M) :
    ∑ x, ipCol C c x * ipCol C c x = 1 / (4 * ((k : ℚ) + 1)) := by
  rw [sum_ipCol_mul, ipCol_zero]
  simp_rw [ipCol_var, ← mul_assoc, mul_comm (sgnQ _) (1 / _), mul_assoc, sgnQ_sq]
  simp
  field_simp
  ring

lemma G0_zz (c : Fin C.M) : G0mat C (Sum.inr c) (Sum.inr c) = 1 / (2 * ((k : ℚ) + 1)) := by
  simp only [G0mat, sum_ipCol_sq, if_true]
  field_simp; ring

end G0P


open Matrix STOC2027BoolCSP.Approximation

namespace G0P

variable {k : ℕ} (C : ConjInstance k)

lemma ipCol_int (c : Fin C.M) (x : Fin (C.n + 1)) :
    ∃ z : ℤ, |z| ≤ (k : ℤ) + 1 ∧ ipCol C c x = (z : ℚ) / (2 * ((k : ℚ) + 1)) := by
  have hk : (0 : ℚ) < 2 * ((k : ℚ) + 1) := by positivity
  by_cases hx : x = 0
  · subst hx
    refine ⟨1, by rw [abs_one]; omega, ?_⟩
    rw [ipCol_zero]; simp
  · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hx
    let z : ℤ := ∑ j : Fin k, if (C.clause c).vars j = i then
      (if (C.clause c).sign j then 1 else -1) else 0
    refine ⟨z, ?_, ?_⟩
    · calc |z| ≤ ∑ j : Fin k, |(if (C.clause c).vars j = i then
            (if (C.clause c).sign j then (1 : ℤ) else -1) else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (1 : ℤ) := by
            apply Finset.sum_le_sum; intro j _; split_ifs <;> simp
        _ = k := by simp
        _ ≤ k + 1 := by omega
    · rw [ipCol_succ]
      simp only [z]
      push_cast
      rw [div_eq_mul_inv, mul_comm, one_mul]
      congr 1

lemma entry_int (p q : Idx C.n C.M) :
    ∃ a : ℤ, |a| ≤ 4 * ((k : ℤ) + 1) ^ 2 ∧
      G0mat C p q = (a : ℚ) / (4 * ((k : ℚ) + 1) ^ 2) := by
  have hk : (0 : ℚ) < (k : ℚ) + 1 := by positivity
  have hkz : (0 : ℤ) ≤ k := by positivity
  have hcol : ∀ c x, ∃ a : ℤ, |a| ≤ 4 * ((k : ℤ) + 1) ^ 2 ∧
      ipCol C c x = (a : ℚ) / (4 * ((k : ℚ) + 1) ^ 2) := by
    intro c x
    obtain ⟨z, hz, he⟩ := ipCol_int C c x
    refine ⟨2 * ((k : ℤ) + 1) * z, ?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * ((k : ℤ) + 1))]
      nlinarith
    · rw [he]; push_cast; field_simp; ring
  rcases p with a | c <;> rcases q with b | c'
  · refine ⟨if a = b then 4 * ((k : ℤ) + 1) ^ 2 else 0, ?_, ?_⟩
    · split_ifs
      · rw [abs_of_nonneg (by positivity)]
      · simp; positivity
    · simp only [G0mat]; split_ifs <;> simp; field_simp
  · exact hcol c' a
  · exact hcol c b
  · choose zf hzf hze using ipCol_int C c'
    let Z : ℤ := zf 0 + ∑ j : Fin k, (if (C.clause c).sign j then 1 else -1) *
      zf ((C.clause c).vars j).succ
    refine ⟨Z + if c = c' then (k : ℤ) + 1 else 0, ?_, ?_⟩
    · have h1 : |Z| ≤ ((k : ℤ) + 1) + ∑ _j : Fin k, ((k : ℤ) + 1) := by
        refine (abs_add_le _ _).trans (add_le_add (hzf 0) ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        have := hzf ((C.clause c).vars j).succ
        split_ifs <;> simpa using this
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      refine (abs_add_le _ _).trans ?_
      have h2 : |(if c = c' then (k : ℤ) + 1 else 0)| ≤ (k : ℤ) + 1 := by
        split_ifs
        · rw [abs_of_nonneg (by positivity)]
        · simp; positivity
      nlinarith
    · simp only [G0mat]
      rw [sum_ipCol_mul]
      simp only [hze, Z]
      push_cast
      have hs : ∀ j : Fin k, sgnQ ((C.clause c).sign j) =
          ((if (C.clause c).sign j then 1 else -1 : ℤ) : ℚ) := by
        intro j; cases (C.clause c).sign j <;> simp [sgnQ]
      have hsum : ∑ x, sgnQ ((C.clause c).sign x) *
          (((zf ((C.clause c).vars x).succ : ℤ) : ℚ) / (2 * ((k : ℚ) + 1))) =
          (∑ x, ((if (C.clause c).sign x then 1 else -1 : ℤ) : ℚ) *
            ((zf ((C.clause c).vars x).succ : ℤ) : ℚ)) / (2 * ((k : ℚ) + 1)) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs]; ring
      rw [hsum]
      push_cast
      split_ifs
      · field_simp; ring
      · field_simp; ring

end G0P


open Matrix STOC2027BoolCSP.Approximation

namespace G0P

variable {k : ℕ} (C : ConjInstance k)

lemma sgnOf_eq (b : Bool) : sgnOf b = ((sgnQ b : ℚ) : ℝ) := by
  cases b <;> simp [sgnOf, sgnQ]

lemma G0_inAffine : C.InAffine (ratToReal (G0mat C)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext p q
    rcases p with a | c <;> rcases q with b | c' <;>
      simp [ratToReal, G0mat, eq_comm, mul_comm]
  · intro i; simp [ratToReal, G0mat]
  · intro c
    simp only [ratToReal, Matrix.map_apply, eIdx, zIdx]
    rw [G0_zz]
    simp [G0mat, ipCol_zero]
  · intro c j
    simp only [ratToReal, Matrix.map_apply, dIdx, zIdx]
    rw [G0_zz]
    simp only [G0mat]
    rw [ipCol_var, sgnOf_eq]
    push_cast; ring

/-- Shared block factor. -/
noncomputable def Bm : Matrix (Fin (C.n + 1)) (Idx C.n C.M) ℝ :=
  fun a p => Sum.elim (fun b => if a = b then (1 : ℝ) else 0) (fun c => ((ipCol C c a : ℚ) : ℝ)) p

noncomputable def Dr : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ => (0 : ℝ)) (fun _ => 1 / (4 * ((k : ℝ) + 1))))

lemma G0_factor : ratToReal (G0mat C) = (Bm C)ᵀ * Bm C + Dr C := by
  ext p q
  rcases p with a | c <;> rcases q with b | c' <;>
    simp [ratToReal, G0mat, Bm, Dr, Matrix.mul_apply, Matrix.diagonal, eq_comm] <;>
    split_ifs <;> simp

lemma quad_G0 (x : Idx C.n C.M → ℝ) :
    x ⬝ᵥ (ratToReal (G0mat C) *ᵥ x) =
      (Bm C *ᵥ x) ⬝ᵥ (Bm C *ᵥ x) + 1 / (4 * ((k : ℝ) + 1)) * ∑ c, x (Sum.inr c) ^ 2 := by
  rw [G0_factor, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  congr 1
  simp [Dr, Matrix.mulVec_diagonal, dotProduct, Fintype.sum_sum_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

lemma Bm_apply (x : Idx C.n C.M → ℝ) (a : Fin (C.n + 1)) :
    (Bm C *ᵥ x) a = x (Sum.inl a) + ∑ c, ((ipCol C c a : ℚ) : ℝ) * x (Sum.inr c) := by
  simp [Bm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

lemma sum_col_sq_real (c : Fin C.M) :
    ∑ a, ((ipCol C c a : ℚ) : ℝ) ^ 2 = 1 / (4 * ((k : ℝ) + 1)) := by
  have h := sum_ipCol_sq C c
  have h2 : ((∑ x, ipCol C c x * ipCol C c x : ℚ) : ℝ) = ((1 / (4 * ((k : ℚ) + 1)) : ℚ) : ℝ) := by
    rw [h]
  push_cast at h2
  simpa [sq] using h2

lemma w_bound (y : Fin C.M → ℝ) :
    ∑ a, (∑ c, ((ipCol C c a : ℚ) : ℝ) * y c) ^ 2 ≤
      (C.M / (4 * ((k : ℝ) + 1))) * ∑ c, y c ^ 2 := by
  calc ∑ a, (∑ c, ((ipCol C c a : ℚ) : ℝ) * y c) ^ 2
      ≤ ∑ a, (∑ c, ((ipCol C c a : ℚ) : ℝ) ^ 2) * ∑ c, y c ^ 2 :=
        Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ c, ∑ a, ((ipCol C c a : ℚ) : ℝ) ^ 2) * ∑ c, y c ^ 2 := by
        rw [← Finset.sum_mul, Finset.sum_comm]
    _ = (C.M / (4 * ((k : ℝ) + 1))) * ∑ c, y c ^ 2 := by
        simp_rw [sum_col_sq_real]
        simp [Finset.sum_const, div_eq_mul_inv]

lemma quad_lower (x : Idx C.n C.M → ℝ) :
    (1 / (2 * (C.M : ℝ) + 4 * ((k : ℝ) + 1))) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (ratToReal (G0mat C) *ᵥ x) := by
  rw [quad_G0]
  set u : Fin (C.n + 1) → ℝ := fun a => x (Sum.inl a)
  set y : Fin C.M → ℝ := fun c => x (Sum.inr c)
  set w : Fin (C.n + 1) → ℝ := fun a => ∑ c, ((ipCol C c a : ℚ) : ℝ) * y c
  have hv : Bm C *ᵥ x = fun a => u a + w a := by
    ext a; rw [Bm_apply]
  have hxx : x ⬝ᵥ x = ∑ a, u a ^ 2 + ∑ c, y c ^ 2 := by
    simp [dotProduct, Fintype.sum_sum_type, u, y, sq]
  have hvv : (Bm C *ᵥ x) ⬝ᵥ (Bm C *ᵥ x) = ∑ a, (u a + w a) ^ 2 := by
    rw [hv]; simp [dotProduct, sq]
  rw [hxx, hvv]
  have hw := w_bound C y
  have hu : ∑ a, u a ^ 2 ≤ 2 * ∑ a, (u a + w a) ^ 2 + 2 * ∑ a, w a ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (u a + 2 * w a)]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hM : (0 : ℝ) ≤ C.M := by positivity
  set V := ∑ a, (u a + w a) ^ 2
  set Y := ∑ c, y c ^ 2
  set U := ∑ a, u a ^ 2
  set W := ∑ a, w a ^ 2
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD : (0 : ℝ) < 2 * C.M + 4 * ((k : ℝ) + 1) := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hD]
  have key : U + Y ≤ 2 * V + (C.M / (2 * ((k : ℝ) + 1)) + 1) * Y := by
    have : 2 * W ≤ C.M / (2 * ((k : ℝ) + 1)) * Y := by
      have h2 : C.M / (2 * ((k : ℝ) + 1)) = 2 * (C.M / (4 * ((k : ℝ) + 1))) := by
        field_simp; ring
      rw [h2]; linarith
    linarith
  have e1 : (V + 1 / (4 * ((k : ℝ) + 1)) * Y) * (2 * C.M + 4 * ((k : ℝ) + 1)) =
      (2 * C.M + 4 * ((k : ℝ) + 1)) * V + (C.M / (2 * ((k : ℝ) + 1)) + 1) * Y := by
    field_simp; ring
  rw [e1]
  have : 2 * V ≤ (2 * C.M + 4 * ((k : ℝ) + 1)) * V := by nlinarith
  linarith

end G0P


open Matrix STOC2027BoolCSP.Approximation

namespace G0P

variable {k : ℕ} (C : ConjInstance k)

lemma herm_of_symm {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} (h : A.IsSymm) : A.IsHermitian := by
  show Aᴴ = A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h

lemma dot_self_nonneg {ι : Type} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

lemma psd_of_quad {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ} (h : A.IsSymm)
    (hq : ∀ x, 0 ≤ x ⬝ᵥ (A *ᵥ x)) : A.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (herm_of_symm h) (by simpa using hq)

lemma quad_frob {ι : Type} [Fintype ι] (E : Matrix ι ι ℝ) (x : ι → ℝ) :
    -(frobNorm E * (x ⬝ᵥ x)) ≤ x ⬝ᵥ (E *ᵥ x) := by
  have h1 : x ⬝ᵥ (E *ᵥ x) = ∑ pq : ι × ι, E pq.1 pq.2 * (x pq.1 * x pq.2) := by
    rw [Fintype.sum_prod_type]
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun pq : ι × ι => -E pq.1 pq.2)
    (fun pq => x pq.1 * x pq.2)
  have h2 : ∑ pq : ι × ι, (-E pq.1 pq.2) ^ 2 = ∑ i, ∑ j, E i j ^ 2 := by
    rw [Fintype.sum_prod_type]; simp
  have h3 : ∑ pq : ι × ι, (x pq.1 * x pq.2) ^ 2 = (x ⬝ᵥ x) ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp [dotProduct, sq, Finset.sum_mul_sum, mul_mul_mul_comm]
  rw [h2, h3, Real.sqrt_sq (dot_self_nonneg x)] at hcs
  have h4 : ∑ pq : ι × ι, -E pq.1 pq.2 * (x pq.1 * x pq.2) = -(x ⬝ᵥ (E *ᵥ x)) := by
    rw [h1, ← Finset.sum_neg_distrib]; simp [neg_mul]
  rw [h4] at hcs
  unfold frobNorm
  linarith

lemma G0_lam_psd :
    (ratToReal (G0mat C) - ((1 : ℝ) / (2 * C.M + 4 * (k + 1))) • (1 : Matrix _ _ ℝ)).PosSemidef := by
  refine psd_of_quad ?_ fun x => ?_
  · exact (G0_inAffine C).1.sub (Matrix.isSymm_one.smul _)
  · rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul, sub_nonneg]
    exact quad_lower C x

lemma G0_feasible : C.Feasible (ratToReal (G0mat C)) := by
  refine ⟨G0_inAffine C, ?_⟩
  have h := (G0_lam_psd C).add ((PosSemidef.one).smul (a := (1 : ℝ) / (2 * C.M + 4 * (k + 1)))
    (by positivity))
  simpa using h

lemma G0_inner (E : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ) (hA : C.InAffine (ratToReal (G0mat C) + E))
    (hE : frobNorm E ≤ ((1 : ℝ) / (2 * C.M + 4 * (k + 1))) / 2) :
    C.Feasible (ratToReal (G0mat C) + E) := by
  refine ⟨hA, psd_of_quad hA.1 fun x => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add]
  have h1 := quad_lower C x
  have h2 := quad_frob E x
  have hx : 0 ≤ x ⬝ᵥ x := dot_self_nonneg x
  have h3 : frobNorm E * (x ⬝ᵥ x) ≤ ((1 : ℝ) / (2 * C.M + 4 * (k + 1))) / 2 * (x ⬝ᵥ x) :=
    mul_le_mul_of_nonneg_right hE hx
  have h4 : 0 ≤ ((1 : ℝ) / (2 * C.M + 4 * (k + 1))) * (x ⬝ᵥ x) := by positivity
  linarith

lemma two_point {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {p q : ι} (hpq : p ≠ q) (a b : ℝ) :
    0 ≤ a * a * A p p + a * b * (A p q + A q p) + b * b * A q q := by
  have h := hA.dotProduct_mulVec_nonneg (Pi.single p a + Pi.single q b)
  simp [Matrix.mulVec_add, Matrix.mulVec_single, dotProduct_add, add_dotProduct,
    single_dotProduct, Pi.single_apply, hpq, hpq.symm] at h
  linarith

lemma feasible_entry_le (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ) (hG : C.Feasible G)
    (p q : Idx C.n C.M) : |G p q| ≤ 1 := by
  obtain ⟨⟨hsym, hdiag, hez, _⟩, hpsd⟩ := hG
  have hd : ∀ p, G p p ≤ 1 := by
    intro p
    rcases p with a | c
    · rw [hdiag]
    · have hq0 : 0 ≤ G (Sum.inr c) (Sum.inr c) := hpsd.diag_nonneg
      have h := two_point hpsd (p := eIdx) (q := zIdx c) (by simp [eIdx, zIdx])
        (-G (Sum.inr c) (Sum.inr c)) 1
      have h1 : G eIdx eIdx = 1 := hdiag 0
      have h2 : G eIdx (zIdx c) = G (Sum.inr c) (Sum.inr c) := hez c
      have h3 : G (zIdx c) eIdx = G (Sum.inr c) (Sum.inr c) := by rw [hsym.apply]; exact h2
      rw [h1, h2, h3] at h
      simp only [zIdx] at h
      nlinarith
  by_cases hpq : p = q
  · subst hpq
    rw [abs_le]
    exact ⟨by linarith [hpsd.diag_nonneg (i := p)], hd p⟩
  · have hs : G q p = G p q := hsym.apply p q
    have h1 := two_point hpsd hpq 1 1
    have h2 := two_point hpsd hpq 1 (-1)
    rw [hs] at h1 h2
    rw [abs_le]
    constructor <;> nlinarith [hd p, hd q]

lemma G0_outer (G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ) (hG : C.Feasible G) :
    frobNorm (G - ratToReal (G0mat C)) ≤ 2 * ((C.n : ℝ) + 1 + C.M) := by
  have hb : ∀ p q, (G - ratToReal (G0mat C)) p q ^ 2 ≤ 4 := by
    intro p q
    have h1 := feasible_entry_le C G hG p q
    have h2 := feasible_entry_le C _ (G0_feasible C) p q
    rw [Matrix.sub_apply, sq, ← abs_mul_abs_self]
    have : |G p q - ratToReal (G0mat C) p q| ≤ 2 := (abs_sub _ _).trans (by linarith)
    nlinarith [abs_nonneg (G p q - ratToReal (G0mat C) p q)]
  unfold frobNorm
  have hsum : ∑ i, ∑ j, (G - ratToReal (G0mat C)) i j ^ 2 ≤ (2 * ((C.n : ℝ) + 1 + C.M)) ^ 2 := by
    calc ∑ i, ∑ j, (G - ratToReal (G0mat C)) i j ^ 2 ≤ ∑ _i : Idx C.n C.M, ∑ _j : Idx C.n C.M, (4 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
      _ = (2 * ((C.n : ℝ) + 1 + C.M)) ^ 2 := by
          simp [Fintype.card_sum]; ring
  calc Real.sqrt _ ≤ Real.sqrt ((2 * ((C.n : ℝ) + 1 + C.M)) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * ((C.n : ℝ) + 1 + C.M) := Real.sqrt_sq (by positivity)

end G0P

theorem solution (k : ℕ) (hk : 5 ≤ k) :
    (∃ c : ℕ, ∀ (C : ConjInstance k) (i j : Idx C.n C.M), (ratCode (G0mat C i j)).length ≤ c) ∧
    ∀ C : ConjInstance k,
      C.Feasible (ratToReal (G0mat C)) ∧
      (ratToReal (G0mat C) - ((1 : ℝ) / (2 * C.M + 4 * (k + 1))) • (1 : Matrix _ _ ℝ)).PosSemidef ∧
      (∀ E : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ, C.InAffine (ratToReal (G0mat C) + E) →
        frobNorm E ≤ ((1 : ℝ) / (2 * C.M + 4 * (k + 1))) / 2 →
          C.Feasible (ratToReal (G0mat C) + E)) ∧
      (∀ G : Matrix (Idx C.n C.M) (Idx C.n C.M) ℝ, C.Feasible G →
        frobNorm (G - ratToReal (G0mat C)) ≤ 2 * ((C.n : ℝ) + 1 + C.M)) := by
  refine ⟨?_, fun C => ⟨G0P.G0_feasible C, G0P.G0_lam_psd C, G0P.G0_inner C, G0P.G0_outer C⟩⟩
  let B : ℤ := 4 * ((k : ℤ) + 1) ^ 2
  let f : ℤ → ℕ := fun a => (ratCode ((a : ℚ) / (4 * ((k : ℚ) + 1) ^ 2))).length
  refine ⟨(Finset.Icc (-B) B).sup f, fun C i j => ?_⟩
  obtain ⟨a, ha, he⟩ := G0P.entry_int C i j
  rw [he]
  exact Finset.le_sup (f := f) (Finset.mem_Icc.mpr (abs_le.mp ha))

