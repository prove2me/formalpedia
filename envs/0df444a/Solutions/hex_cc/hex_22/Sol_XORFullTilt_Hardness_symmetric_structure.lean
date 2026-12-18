-- Prove2me | solution 1 for XORFullTilt.Hardness.symmetric_structure
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:49:45.578304+00:00
-- url     : https://prove2.me/submissions/16c678a9-aade-40eb-b371-24eceb1d4fcc

import Mathlib
import Definitions.hex_94.hex_e0.Def_XORFullTilt_Hardness_VectorDual
import Theorems.hex_cf.hex_16.Thm_ConvexOptimization_sdp_strong_duality

open Matrix Kronecker

open XORFullTilt.Hardness

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section Quad

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- `w^T M w` for `M = dualSlack G a b` and `w = s ⊕ t`. -/
lemma x44_quad (G : XORGame X Y) (a : X → ℝ) (b : Y → ℝ) (s : X → ℝ) (t : Y → ℝ) :
    (Sum.elim s t) ⬝ᵥ (dualSlack G a b *ᵥ Sum.elim s t) =
      ∑ x, a x * s x ^ 2 + ∑ y, b y * t y ^ 2 - 2 * ∑ x, ∑ y, gameMatrix G x y * s x * t y := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, dualSlack]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    neg_mul, Finset.sum_neg_distrib]
  have e1 : ∀ x, s x * (a x * s x + -∑ y, gameMatrix G x y * t y) =
      a x * s x ^ 2 - ∑ y, gameMatrix G x y * s x * t y := by
    intro x
    rw [mul_add, mul_neg, Finset.mul_sum, sub_eq_add_neg]
    congr 1
    · ring
    · congr 1
      apply Finset.sum_congr rfl; intro y _; ring
  have e2 : ∀ y, t y * (-∑ x, gameMatrix G x y * s x + b y * t y) =
      b y * t y ^ 2 - ∑ x, gameMatrix G x y * s x * t y := by
    intro y
    rw [mul_add, mul_neg, Finset.mul_sum, sub_eq_add_neg, add_comm]
    congr 1
    · ring
    · congr 1
      apply Finset.sum_congr rfl; intro x _; ring
  simp only [e1, e2, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun y x => gameMatrix G x y * s x * t y)]
  ring

/-- the coordinate-`i` stacked vector of a vector correlation -/
def x44_stack {n : ℕ} (C : VectorCorrelation X Y n) (i : Fin n) : X ⊕ Y → ℝ :=
  Sum.elim (fun x => C.u x i) (fun y => C.v y i)

lemma x44_slack (G : XORGame X Y) (α : ℝ) {n : ℕ} (C : VectorCorrelation X Y n) :
    ∑ i, (x44_stack C i) ⬝ᵥ (dualSlack G (fun _ => α) (fun _ => α) *ᵥ x44_stack C i) =
      α * (Fintype.card X + Fintype.card Y) - 2 * vectorBias G C := by
  simp only [x44_stack, x44_quad]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hu : ∑ i, ∑ x, α * C.u x i ^ 2 = α * Fintype.card X := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, C.u_unit, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have hv : ∑ i, ∑ y, α * C.v y i ^ 2 = α * Fintype.card Y := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, C.v_unit, mul_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have hb : ∑ i, 2 * ∑ x, ∑ y, gameMatrix G x y * C.u x i * C.v y i = 2 * vectorBias G C := by
    rw [← Finset.mul_sum]
    congr 1
    unfold vectorBias
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    ring
  rw [hu, hv, hb]
  ring

lemma x44_weak (G : XORGame X Y) (α : ℝ)
    (hpsd : (dualSlack G (fun _ => α) (fun _ => α)).PosSemidef) {n : ℕ}
    (C : VectorCorrelation X Y n) :
    2 * vectorBias G C ≤ α * (Fintype.card X + Fintype.card Y) := by
  have h := x44_slack G α C
  have h0 : 0 ≤ ∑ i, (x44_stack C i) ⬝ᵥ (dualSlack G (fun _ => α) (fun _ => α) *ᵥ x44_stack C i) :=
    Finset.sum_nonneg (fun i _ => hpsd.dotProduct_mulVec_nonneg (x44_stack C i))
  linarith

end Quad

section Bound

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma x44_symm (G : XORGame X Y) (a : X → ℝ) (b : Y → ℝ) :
    (dualSlack G a b)ᵀ = dualSlack G a b := by
  ext i j
  rcases i with x | y <;> rcases j with z | w <;>
    simp only [dualSlack, Matrix.transpose_apply] <;> split_ifs <;> simp_all

lemma x44_dot_symm (G : XORGame X Y) (a : X → ℝ) (b : Y → ℝ) (v w : X ⊕ Y → ℝ) :
    v ⬝ᵥ (dualSlack G a b *ᵥ w) = (dualSlack G a b *ᵥ v) ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, x44_symm]

lemma x44_upper (G : XORGame X Y) (α : ℝ)
    (hpsd : (dualSlack G (fun _ => α) (fun _ => α)).PosSemidef) (w : X ⊕ Y → ℝ) :
    w ⬝ᵥ (dualSlack G (fun _ => α) (fun _ => α) *ᵥ w) ≤ 2 * α * (w ⬝ᵥ w) := by
  have hw : w = Sum.elim (fun x => w (Sum.inl x)) (fun y => w (Sum.inr y)) := by
    ext k; rcases k with x | y <;> rfl
  have h1 := hpsd.dotProduct_mulVec_nonneg
    (Sum.elim (fun x => w (Sum.inl x)) (fun y => -w (Sum.inr y)))
  simp only [star_trivial] at h1
  rw [x44_quad] at h1
  rw [hw, x44_quad]
  have hww : Sum.elim (fun x => w (Sum.inl x)) (fun y => w (Sum.inr y)) ⬝ᵥ
      Sum.elim (fun x => w (Sum.inl x)) (fun y => w (Sum.inr y)) =
      ∑ x, w (Sum.inl x) ^ 2 + ∑ y, w (Sum.inr y) ^ 2 := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sq]
  rw [hww]
  have e1 : ∑ x, ∑ y, gameMatrix G x y * w (Sum.inl x) * -w (Sum.inr y) =
      -∑ x, ∑ y, gameMatrix G x y * w (Sum.inl x) * w (Sum.inr y) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro y _; ring
  rw [e1] at h1
  simp only [neg_sq] at h1
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h1 ⊢
  nlinarith

lemma x44_cs (M : Matrix (X ⊕ Y) (X ⊕ Y) ℝ) (hM : M.PosSemidef) (hs : Mᵀ = M)
    (w z : X ⊕ Y → ℝ) :
    (w ⬝ᵥ (M *ᵥ z)) ^ 2 ≤ (w ⬝ᵥ (M *ᵥ w)) * (z ⬝ᵥ (M *ᵥ z)) := by
  have hsym : z ⬝ᵥ (M *ᵥ w) = w ⬝ᵥ (M *ᵥ z) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, dotProduct_comm]
  have hq : ∀ t : ℝ, 0 ≤ (z ⬝ᵥ (M *ᵥ z)) * (t * t) + (2 * (w ⬝ᵥ (M *ᵥ z))) * t +
      (w ⬝ᵥ (M *ᵥ w)) := by
    intro t
    have := hM.dotProduct_mulVec_nonneg (w + t • z)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym] at this
    nlinarith [this]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith [hd]

lemma x44_norm (G : XORGame X Y) (α : ℝ)
    (hpsd : (dualSlack G (fun _ => α) (fun _ => α)).PosSemidef) (hα : 0 ≤ α)
    (w : X ⊕ Y → ℝ) :
    (dualSlack G (fun _ => α) (fun _ => α) *ᵥ w) ⬝ᵥ (dualSlack G (fun _ => α) (fun _ => α) *ᵥ w) ≤
      2 * α * (w ⬝ᵥ (dualSlack G (fun _ => α) (fun _ => α) *ᵥ w)) := by
  set M := dualSlack G (fun _ => α) (fun _ => α) with hM
  set z := M *ᵥ w with hz
  have hcs := x44_cs M hpsd (x44_symm G _ _) w z
  have hwz : w ⬝ᵥ (M *ᵥ z) = z ⬝ᵥ z := by
    rw [hz, x44_dot_symm]
  rw [hwz] at hcs
  have hup := x44_upper G α hpsd z
  have hww := hpsd.dotProduct_mulVec_nonneg w
  simp only [star_trivial] at hww
  have hzz : 0 ≤ z ⬝ᵥ z := by
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  rcases eq_or_lt_of_le hzz with h0 | hpos
  · rw [← h0]; positivity
  · have : (z ⬝ᵥ z) ^ 2 ≤ (w ⬝ᵥ (M *ᵥ w)) * (2 * α * (z ⬝ᵥ z)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hup hww)
    nlinarith [this]

end Bound

section Attain

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- the off-diagonal game matrix on `X ⊕ Y` -/
noncomputable def x44_Ht (G : XORGame X Y) : Matrix (X ⊕ Y) (X ⊕ Y) ℝ := fun k l =>
  match k, l with
  | Sum.inl x, Sum.inr y => gameMatrix G x y
  | Sum.inr y, Sum.inl x => gameMatrix G x y
  | _, _ => 0

lemma x44_slack_eq (G : XORGame X Y) (a : X → ℝ) (b : Y → ℝ) (k l : X ⊕ Y) :
    dualSlack G a b k l = (if k = l then Sum.elim a b k else 0) - x44_Ht G k l := by
  rcases k with x | y <;> rcases l with z | w <;>
    simp [dualSlack, x44_Ht, Sum.inl.injEq, Sum.inr.injEq]

lemma x44_Ht_symm (G : XORGame X Y) (k l : X ⊕ Y) : x44_Ht G k l = x44_Ht G l k := by
  rcases k with x | y <;> rcases l with z | w <;> rfl

open scoped MatrixOrder in
lemma x44_attain (G : XORGame X Y) (α : ℝ) (hdual : UniformOptimalBias G α) :
    ∃ (m : ℕ) (C : VectorCorrelation X Y m),
      vectorBias G C = dualObjective (fun _ : X => α) (fun _ : Y => α) := by
  classical
  set e := Fintype.equivFin (X ⊕ Y) with he
  set nn := Fintype.card (X ⊕ Y) with hnn
  set G' : Matrix (Fin nn) (Fin nn) ℝ := fun i j => x44_Ht G (e.symm i) (e.symm j) with hG'
  set F : Fin nn → Matrix (Fin nn) (Fin nn) ℝ := fun i => -(Matrix.single i i (1 : ℝ)) with hF
  set c : Fin nn → ℝ := fun _ => 1 / 2 with hc
  set d0 := dualObjective (fun _ : X => α) (fun _ : Y => α) with hd0
  have hsum : ∀ (x : Fin nn → ℝ) i j, (∑ i', x i' • F i') i j = -(if i = j then x i else 0) := by
      intro x i j
      rw [Matrix.sum_apply]
      simp only [hF, Matrix.smul_apply, Matrix.neg_apply, Matrix.single_apply, smul_eq_mul,
        mul_neg, Finset.sum_neg_distrib]
      congr 1
      by_cases hij : i = j
      · subst hij
        simp
      · rw [if_neg hij]
        apply Finset.sum_eq_zero
        intro i' _
        rw [if_neg]
        · simp
        · rintro ⟨h1, h2⟩
          exact hij (h1.symm.trans h2)
  have hslack : ∀ x : Fin nn → ℝ, -(G' + ∑ i, x i • F i) =
      (dualSlack G (fun x' => x (e (Sum.inl x'))) (fun y => x (e (Sum.inr y)))).submatrix
        e.symm e.symm := by
    intro x
    ext i j
    obtain ⟨k, rfl⟩ := e.surjective i
    obtain ⟨l, rfl⟩ := e.surjective j
    rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, x44_slack_eq,
      Matrix.neg_apply, Matrix.add_apply, hsum x]
    simp only [hG', Equiv.symm_apply_apply, e.injective.eq_iff]
    by_cases hkl : k = l
    · subst hkl
      rcases k with x' | y <;> simp <;> ring
    · simp [hkl]
  have hfeas : ∀ x : Fin nn → ℝ, (-(G' + ∑ i, x i • F i)).PosSemidef ↔
      (dualSlack G (fun x' => x (e (Sum.inl x'))) (fun y => x (e (Sum.inr y)))).PosSemidef := by
    intro x
    rw [hslack x]
    exact Matrix.posSemidef_submatrix_equiv e.symm
  have hobj : ∀ x : Fin nn → ℝ, c ⬝ᵥ x =
      dualObjective (fun x' => x (e (Sum.inl x'))) (fun y => x (e (Sum.inr y))) := by
    intro x
    have h1 : ∑ i, x i = ∑ x', x (e (Sum.inl x')) + ∑ y, x (e (Sum.inr y)) := by
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [hc, dotProduct, dualObjective]
    rw [← Finset.mul_sum, h1]
    ring
  set S := (fun x : Fin nn → ℝ => c ⬝ᵥ x) '' {x | (-(G' + ∑ i, x i • F i)).PosSemidef} with hS
  have hlow : ∀ v ∈ S, d0 ≤ v := by
    rintro v ⟨x, hx, rfl⟩
    simp only [hobj]
    exact hdual.2 _ _ ((hfeas x).mp hx)
  have hmem : d0 ∈ S := ⟨fun _ => α, (hfeas _).mpr hdual.1, by simp only [hobj]; rfl⟩
  have hbdd : BddBelow S := ⟨d0, hlow⟩
  have hinf : sInf S = d0 := le_antisymm (csInf_le hbdd hmem) (le_csInf ⟨d0, hmem⟩ hlow)
  have hFs : ∀ i, (F i).IsSymm := by
    intro i
    simp only [hF, Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_single]
  have hGs : G'.IsSymm := by
    ext i j
    simp only [hG', Matrix.transpose_apply]
    exact x44_Ht_symm G _ _
  have hxs : (-(G' + ∑ i, (fun _ => α + 1) i • F i)).PosDef := by
    have heq : -(G' + ∑ i, (fun _ => α + 1) i • F i) = -(G' + ∑ i, (fun _ => α) i • F i) + 1 := by
      ext i j
      rw [Matrix.add_apply, Matrix.neg_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.add_apply,
        hsum, hsum, Matrix.one_apply]
      split_ifs <;> ring
    rw [heq]
    exact Matrix.PosDef.posSemidef_add ((hfeas _).mpr hdual.1) Matrix.PosDef.one
  obtain ⟨Z, hZ, hZd, hZt⟩ :=
    ConvexOptimization.sdp_strong_duality c F hFs G' hGs (fun _ => α + 1) hxs hbdd
  have hZt' : (G' * Z).trace = d0 := hZt.trans hinf
  have hdiag : ∀ i, Z i i = 1 / 2 := by
    intro i
    have h := hZd i
    have htr : (F i * Z).trace = -Z i i := by
      have h1 : (Matrix.single i i (1 : ℝ) * Z).trace = Z i i := by
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul,
          zero_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          apply Finset.sum_eq_zero
          intro j _
          rw [if_neg]
          rintro ⟨h1, _⟩
          exact hb h1.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [hF, Matrix.neg_mul, Matrix.trace_neg, h1]
    rw [htr] at h
    simp only [hc] at h
    linarith
  have hZsym : ∀ i j, Z i j = Z j i := by
    intro i j
    have := hZ.1.apply i j
    simpa using this.symm
  set Z2 : Matrix (Fin nn) (Fin nn) ℝ := (2 : ℝ) • Z with hZ2
  have hZ2p : Z2.PosSemidef := hZ.smul (by norm_num)
  have h0 : (0 : Matrix (Fin nn) (Fin nn) ℝ) ≤ Z2 := by rwa [Matrix.nonneg_iff_posSemidef]
  set B := CFC.sqrt Z2 with hBdef
  have hBB : B * B = Z2 := CFC.sqrt_mul_sqrt_self Z2 h0
  have hBh : Bᴴ = B := by
    have hB0 : (0 : Matrix (Fin nn) (Fin nn) ℝ) ≤ B := CFC.sqrt_nonneg Z2
    rw [Matrix.nonneg_iff_posSemidef] at hB0
    exact hB0.1
  have hBsym : ∀ i k, B i k = B k i := by
    intro i k
    have := congrFun (congrFun hBh k) i
    simpa [Matrix.conjTranspose_apply] using this
  have hgram : ∀ k l, ∑ i, B i k * B i l = Z2 k l := by
    intro k l
    rw [← hBB, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [hBsym i k]
  have hunit : ∀ k, ∑ i, (B i k) ^ 2 = 1 := by
    intro k
    have := hgram k k
    simp only [hZ2, Matrix.smul_apply, smul_eq_mul, hdiag] at this
    simp only [sq]
    linarith
  refine ⟨nn, ⟨fun x' i => B i (e (Sum.inl x')), fun y i => B i (e (Sum.inr y)),
    fun x' => hunit _, fun y => hunit _⟩, ?_⟩
  rw [← hZt']
  unfold vectorBias
  simp only [hgram]
  -- trace computation
  have htr : (G' * Z).trace = ∑ k, ∑ l, x44_Ht G k l * Z (e l) (e k) := by
    rw [Matrix.trace, ← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro k _
    rw [Matrix.diag_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
    apply Finset.sum_congr rfl; intro l _
    simp only [hG', Equiv.symm_apply_apply]
  rw [htr, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, x44_Ht, zero_mul, Finset.sum_const_zero, zero_add, add_zero,
    hZ2, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm (f := fun y x => gameMatrix G x y * Z (e (Sum.inl x)) (e (Sum.inr y)))]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  rw [hZsym (e (Sum.inr y)) (e (Sum.inl x))]
  ring

end Attain

section Classical

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

open scoped MatrixOrder ComplexOrder

/-- the deterministic measurement answering `c` -/
noncomputable def x44_det (d : ℕ) (c : Bool) : Measurement Bool d where
  mats a := if a = c then 1 else 0
  nonneg a := by
    by_cases h : a = c
    · simp only [h, if_true]
      exact (Matrix.PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℂ).PosSemidef).nonneg
    · simp [h]
  normalized := by
    cases c <;> simp [Fintype.sum_bool]

lemma x44_effect_det (d : ℕ) (c a : Bool) :
    effect (x44_det d c) a = if a = c then 1 else 0 := by
  unfold effect x44_det
  dsimp only
  split_ifs <;> simp

/-- the unit product state in dimension `1 × 1` -/
noncomputable def x44_st : State 1 1 where
  vec := fun _ => 1
  unit := by simp

lemma x44_born_det (P Q : Matrix (Fin 1) (Fin 1) ℂ) :
    born x44_st P Q = (P 0 0 * Q 0 0).re := by
  unfold born x44_st
  simp [dotProduct, Matrix.mulVec, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]

lemma x44_born_nonneg {d e : ℕ} (ψ : State d e) (P : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin e) (Fin e) ℂ) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ born ψ P Q := by
  unfold born
  have h := (hP.kronecker hQ).dotProduct_mulVec_nonneg ψ.vec
  exact (Complex.nonneg_iff.mp h).1

lemma x44_born_add_left {d e : ℕ} (ψ : State d e) (P P' : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ (P + P') Q = born ψ P Q + born ψ P' Q := by
  unfold born
  rw [Matrix.add_kronecker, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma x44_born_add_right {d e : ℕ} (ψ : State d e) (P : Matrix (Fin d) (Fin d) ℂ)
    (Q Q' : Matrix (Fin e) (Fin e) ℂ) : born ψ P (Q + Q') = born ψ P Q + born ψ P Q' := by
  unfold born
  rw [Matrix.kronecker_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma x44_born_one {d e : ℕ} (ψ : State d e) : born ψ 1 1 = 1 := by
  unfold born
  rw [Matrix.one_kronecker_one, Matrix.one_mulVec]
  have h := ψ.unit
  simp only [dotProduct, Pi.star_apply]
  rw [Complex.re_sum]
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]

lemma x44_effect_sum {d : ℕ} (P : Measurement Bool d) :
    effect P false + effect P true = 1 := by
  have h := P.normalized
  rw [Fintype.sum_bool] at h
  unfold effect
  have := congrArg Subtype.val h
  simpa [add_comm] using this

lemma x44_effect_psd {d : ℕ} (P : Measurement Bool d) (a : Bool) : (effect P a).PosSemidef := by
  have h := P.nonneg a
  unfold effect
  rw [← Matrix.nonneg_iff_posSemidef]
  exact h

lemma x44_strategy_le_one {d e : ℕ} (G : XORGame X Y)
    (S : QuantumStrategy X Y Bool Bool d e) : strategyValue G.game S ≤ 1 := by
  unfold strategyValue
  have hrow : ∀ x y, ∑ a, ∑ b, G.game.μ x y * (if G.game.D x y a b then 1 else 0) *
      born S.state (effect (S.alice x) a) (effect (S.bob y) b) ≤ G.game.μ x y := by
    intro x y
    have hsum : ∑ a, ∑ b, born S.state (effect (S.alice x) a) (effect (S.bob y) b) = 1 := by
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, ← x44_born_add_right,
        ← x44_born_add_right, add_comm (effect (S.bob y) true), x44_effect_sum,
        ← x44_born_add_left, add_comm (effect (S.alice x) true), x44_effect_sum, x44_born_one]
    calc ∑ a, ∑ b, G.game.μ x y * (if G.game.D x y a b then 1 else 0) *
          born S.state (effect (S.alice x) a) (effect (S.bob y) b)
        ≤ ∑ a, ∑ b, G.game.μ x y * born S.state (effect (S.alice x) a) (effect (S.bob y) b) := by
          apply Finset.sum_le_sum; intro a _
          apply Finset.sum_le_sum; intro b _
          have hb := x44_born_nonneg S.state _ _ (x44_effect_psd (S.alice x) a)
            (x44_effect_psd (S.bob y) b)
          have hμ := G.game.μ_nonneg x y
          split_ifs
          · simp
          · simp only [mul_zero, zero_mul]
            exact mul_nonneg hμ hb
      _ = G.game.μ x y := by
          simp only [← Finset.mul_sum, hsum, mul_one]
  calc ∑ x, ∑ y, ∑ a, ∑ b, G.game.μ x y * (if G.game.D x y a b then 1 else 0) *
        born S.state (effect (S.alice x) a) (effect (S.bob y) b)
      ≤ ∑ x, ∑ y, G.game.μ x y := Finset.sum_le_sum (fun x _ => Finset.sum_le_sum
        (fun y _ => hrow x y))
    _ = 1 := G.game.μ_sum_one

lemma x44_det_le (G : XORGame X Y) (g : X → Bool) (h : Y → Bool) :
    deterministicValue G.game g h ≤ quantumValue G.game := by
  let S : QuantumStrategy X Y Bool Bool 1 1 :=
    { state := x44_st, alice := fun x => x44_det 1 (g x), bob := fun y => x44_det 1 (h y) }
  have hS : strategyValue G.game S = deterministicValue G.game g h := by
    unfold strategyValue deterministicValue
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    simp only [S, x44_effect_det, x44_born_det]
    rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    cases hg : g x <;> cases hh : h y <;> simp
  have hbdd : BddAbove {v | ∃ d e : ℕ, ∃ S : QuantumStrategy X Y Bool Bool d e,
      v = strategyValue G.game S} := by
    refine ⟨1, ?_⟩
    rintro v ⟨d, e, S', rfl⟩
    exact x44_strategy_le_one G S'
  unfold quantumValue
  rw [← hS]
  exact le_csSup hbdd ⟨1, 1, S, rfl⟩

end Classical

section Cube

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- the sign of a bit -/
def x44_sg (b : Bool) : ℝ := if b then -1 else 1

lemma x44_bias_det (G : XORGame X Y) (g : X → Bool) (h : Y → Bool) :
    ∑ x, ∑ y, gameMatrix G x y * x44_sg (g x) * x44_sg (h y) =
      2 * deterministicValue G.game g h - 1 := by
  have key : ∀ x y, gameMatrix G x y * x44_sg (g x) * x44_sg (h y) =
      2 * (G.game.μ x y * (if G.game.D x y (g x) (h y) then 1 else 0)) - G.game.μ x y := by
    intro x y
    rw [G.rule]
    unfold gameMatrix x44_sg
    cases G.f x y <;> cases g x <;> cases h y <;> simp <;> ring
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => key x y))]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [G.game.μ_sum_one]
  rfl

lemma x44_abs_sg (r : ℝ) : x44_sg (decide (r < 0)) * r = |r| := by
  unfold x44_sg
  by_cases h : r < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

lemma x44_cube (G : XORGame X Y) (s : X → ℝ) (t : Y → ℝ) (hs : ∀ x, |s x| ≤ 1)
    (ht : ∀ y, |t y| ≤ 1) :
    ∑ x, ∑ y, gameMatrix G x y * s x * t y ≤ quantumBias G := by
  set r : X → ℝ := fun x => ∑ y, gameMatrix G x y * t y with hr
  set g : X → Bool := fun x => decide (r x < 0) with hg
  set q : Y → ℝ := fun y => ∑ x, gameMatrix G x y * x44_sg (g x) with hq
  set h : Y → Bool := fun y => decide (q y < 0) with hh
  have step1 : ∑ x, ∑ y, gameMatrix G x y * s x * t y ≤ ∑ x, x44_sg (g x) * r x := by
    have e1 : ∑ x, ∑ y, gameMatrix G x y * s x * t y = ∑ x, s x * r x := by
      apply Finset.sum_congr rfl; intro x _
      simp only [hr, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _; ring
    rw [e1]
    apply Finset.sum_le_sum; intro x _
    rw [hg, x44_abs_sg]
    calc s x * r x ≤ |s x * r x| := le_abs_self _
      _ = |s x| * |r x| := abs_mul _ _
      _ ≤ 1 * |r x| := mul_le_mul_of_nonneg_right (hs x) (abs_nonneg _)
      _ = |r x| := one_mul _
  have step2 : ∑ x, x44_sg (g x) * r x ≤ ∑ y, x44_sg (h y) * q y := by
    have e2 : ∑ x, x44_sg (g x) * r x = ∑ y, t y * q y := by
      simp only [hr, hq, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro x _; ring
    rw [e2]
    apply Finset.sum_le_sum; intro y _
    rw [hh, x44_abs_sg]
    calc t y * q y ≤ |t y * q y| := le_abs_self _
      _ = |t y| * |q y| := abs_mul _ _
      _ ≤ 1 * |q y| := mul_le_mul_of_nonneg_right (ht y) (abs_nonneg _)
      _ = |q y| := one_mul _
  have e3 : ∑ y, x44_sg (h y) * q y = ∑ x, ∑ y, gameMatrix G x y * x44_sg (g x) * x44_sg (h y) := by
    simp only [hq, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _; ring
  have hdet := x44_det_le G g h
  unfold quantumBias
  linarith [step1, step2, e3, x44_bias_det G g h]

lemma x44_qb_nonneg (G : XORGame X Y) : 0 ≤ quantumBias G := by
  have := x44_cube G (fun _ => 0) (fun _ => 0) (fun _ => by simp) (fun _ => by simp)
  simpa using this

lemma x44_coord_le (s : X → ℝ) (x : X) : |s x| ≤ Real.sqrt (∑ x', s x' ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun x' => s x' ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)

lemma x44_bilin (G : XORGame X Y) (s : X → ℝ) (t : Y → ℝ) :
    2 * ∑ x, ∑ y, gameMatrix G x y * s x * t y ≤
      quantumBias G * (∑ x, s x ^ 2 + ∑ y, t y ^ 2) := by
  set β := quantumBias G
  have hβ : 0 ≤ β := x44_qb_nonneg G
  set A := Real.sqrt (∑ x, s x ^ 2) with hA
  set B := Real.sqrt (∑ y, t y ^ 2) with hB
  have hA2 : A ^ 2 = ∑ x, s x ^ 2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hB2 : B ^ 2 = ∑ y, t y ^ 2 := Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hA0 with hAz | hApos
  · have hs0 : ∀ x, s x = 0 := by
      intro x
      have := x44_coord_le s x
      rw [← hA, ← hAz] at this
      exact abs_nonpos_iff.mp this
    simp only [hs0, mul_zero, zero_mul, Finset.sum_const_zero]
    have : 0 ≤ ∑ y, t y ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    norm_num
    nlinarith [mul_nonneg hβ this]
  rcases eq_or_lt_of_le hB0 with hBz | hBpos
  · have ht0 : ∀ y, t y = 0 := by
      intro y
      have := x44_coord_le t y
      rw [← hB, ← hBz] at this
      exact abs_nonpos_iff.mp this
    simp only [ht0, mul_zero, Finset.sum_const_zero]
    have : 0 ≤ ∑ x, s x ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    norm_num
    nlinarith [mul_nonneg hβ this]
  have hc := x44_cube G (fun x => s x / A) (fun y => t y / B)
    (fun x => by rw [abs_div, abs_of_pos hApos, div_le_one hApos]; exact x44_coord_le s x)
    (fun y => by rw [abs_div, abs_of_pos hBpos, div_le_one hBpos]; exact x44_coord_le t y)
  have hsc : ∑ x, ∑ y, gameMatrix G x y * (s x / A) * (t y / B) =
      (∑ x, ∑ y, gameMatrix G x y * s x * t y) / (A * B) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro y _
    field_simp
  rw [hsc, div_le_iff₀ (mul_pos hApos hBpos)] at hc
  rw [← hA2, ← hB2]
  nlinarith [sq_nonneg (A - B), mul_nonneg hβ (sq_nonneg (A - B))]

lemma x44_feas (G : XORGame X Y) :
    (dualSlack G (fun _ => quantumBias G) (fun _ => quantumBias G)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, x44_symm]
  · intro w
    simp only [star_trivial]
    have hw : w = Sum.elim (fun x => w (Sum.inl x)) (fun y => w (Sum.inr y)) := by
      ext k; rcases k with x | y <;> rfl
    rw [hw, x44_quad]
    have := x44_bilin G (fun x => w (Sum.inl x)) (fun y => w (Sum.inr y))
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    linarith

end Cube

section Main

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma x44_opt (G : XORGame X Y) (α : ℝ) (hdual : UniformOptimalBias G α) :
    optimalVectorBias G = α * (Fintype.card X + Fintype.card Y) / 2 := by
  have hd0 : dualObjective (fun _ : X => α) (fun _ : Y => α) =
      α * (Fintype.card X + Fintype.card Y) / 2 := by
    unfold dualObjective
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  obtain ⟨m, C0, hC0⟩ := x44_attain G α hdual
  rw [hd0] at hC0
  have hup : ∀ v ∈ {v | ∃ n, ∃ C : VectorCorrelation X Y n, v = vectorBias G C},
      v ≤ α * (Fintype.card X + Fintype.card Y) / 2 := by
    rintro v ⟨n, C, rfl⟩
    have := x44_weak G α hdual.1 C
    linarith
  unfold optimalVectorBias
  apply le_antisymm
  · exact csSup_le ⟨_, m, C0, rfl⟩ hup
  · rw [← hC0]
    exact le_csSup ⟨_, hup⟩ ⟨m, C0, rfl⟩

lemma x44_Mx (G : XORGame X Y) (α : ℝ) {n : ℕ} (C : VectorCorrelation X Y n) (i : Fin n) (x : X) :
    (dualSlack G (fun _ => α) (fun _ => α) *ᵥ x44_stack C i) (Sum.inl x) =
      α * C.u x i - ∑ y, gameMatrix G x y * C.v y i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x44_stack, Sum.elim_inl,
    Sum.elim_inr, dualSlack, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    neg_mul, Finset.sum_neg_distrib]
  ring

lemma x44_My (G : XORGame X Y) (α : ℝ) {n : ℕ} (C : VectorCorrelation X Y n) (i : Fin n) (y : Y) :
    (dualSlack G (fun _ => α) (fun _ => α) *ᵥ x44_stack C i) (Sum.inr y) =
      α * C.v y i - ∑ x, gameMatrix G x y * C.u x i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, x44_stack, Sum.elim_inl,
    Sum.elim_inr, dualSlack, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    neg_mul, Finset.sum_neg_distrib]
  ring

end Main

/-- Lemma 4.4, p.22; squared Euclidean norms, summed rather than averaged. -/
theorem solution {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (G : XORGame X Y)
    (hcard : Fintype.card X = Fintype.card Y) (α : ℝ) (hdual : UniformOptimalBias G α)
    (ε : NNReal) {n : ℕ} (C : VectorCorrelation X Y n)
    (hnear : vectorBias G C ≥ optimalVectorBias G - 2*(ε : ℝ)) :
    (∑ x, ∑ i, ((∑ y, gameMatrix G x y * C.v y i) - α * C.u x i)^2) ≤
      4*(α + 4*quantumBias G)*(ε : ℝ) ∧
    (∑ y, ∑ i, ((∑ x, gameMatrix G x y * C.u x i) - α * C.v y i)^2) ≤
      4*(α + 4*quantumBias G)*(ε : ℝ) := by
  have hXne : 0 < Fintype.card X := by
    rcases Nat.eq_zero_or_pos (Fintype.card X) with h | h
    · exfalso
      have h1 := G.game.μ_sum_one
      rw [Fintype.card_eq_zero_iff] at h
      simp [Finset.univ_eq_empty] at h1
    · exact h
  set M := dualSlack G (fun _ => α) (fun _ => α) with hM
  have hpsd : M.PosSemidef := hdual.1
  have hα0 : 0 ≤ α := by
    obtain ⟨x0⟩ := Fintype.card_pos_iff.mp hXne
    have h := hpsd.dotProduct_mulVec_nonneg (Sum.elim (Pi.single x0 (1 : ℝ)) (fun _ : Y => (0 : ℝ)))
    simp only [star_trivial] at h
    rw [hM, x44_quad] at h
    simp only [Pi.single_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_ite, mul_one, ite_pow,
      one_pow, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    simpa using h
  have hε0 : (0 : ℝ) ≤ ε := ε.2
  have hopt := x44_opt G α hdual
  have hsl := x44_slack G α C
  have hslack_le : ∑ i, (x44_stack C i) ⬝ᵥ (M *ᵥ x44_stack C i) ≤ 4 * (ε : ℝ) := by
    rw [hM, hsl]
    linarith
  have hnorm : ∑ i, (M *ᵥ x44_stack C i) ⬝ᵥ (M *ᵥ x44_stack C i) ≤ 2 * α * (4 * (ε : ℝ)) := by
    calc ∑ i, (M *ᵥ x44_stack C i) ⬝ᵥ (M *ᵥ x44_stack C i)
        ≤ ∑ i, 2 * α * ((x44_stack C i) ⬝ᵥ (M *ᵥ x44_stack C i)) :=
          Finset.sum_le_sum (fun i _ => x44_norm G α hpsd hα0 (x44_stack C i))
      _ = 2 * α * ∑ i, (x44_stack C i) ⬝ᵥ (M *ᵥ x44_stack C i) := by rw [Finset.mul_sum]
      _ ≤ 2 * α * (4 * (ε : ℝ)) := mul_le_mul_of_nonneg_left hslack_le (by positivity)
  have hαβ : α ≤ quantumBias G := by
    have h := hdual.2 _ _ (x44_feas G)
    unfold dualObjective at h
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    have hpos : (0 : ℝ) < Fintype.card X + Fintype.card Y := by
      have : (0 : ℝ) < Fintype.card X := by exact_mod_cast hXne
      positivity
    nlinarith
  have hβ0 := x44_qb_nonneg G
  have hfin : 2 * α * (4 * (ε : ℝ)) ≤ 4 * (α + 4 * quantumBias G) * (ε : ℝ) := by
    nlinarith [mul_nonneg hε0 (sub_nonneg.mpr hαβ), mul_nonneg hε0 hβ0]
  have hdot : ∀ i, (M *ᵥ x44_stack C i) ⬝ᵥ (M *ᵥ x44_stack C i) =
      ∑ x, ((∑ y, gameMatrix G x y * C.v y i) - α * C.u x i) ^ 2 +
        ∑ y, ((∑ x, gameMatrix G x y * C.u x i) - α * C.v y i) ^ 2 := by
    intro i
    rw [dotProduct, Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl; intro x _
      rw [hM, x44_Mx]; ring
    · apply Finset.sum_congr rfl; intro y _
      rw [hM, x44_My]; ring
  have hX : ∑ x, ∑ i, ((∑ y, gameMatrix G x y * C.v y i) - α * C.u x i) ^ 2 ≤
      ∑ i, (M *ᵥ x44_stack C i) ⬝ᵥ (M *ᵥ x44_stack C i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro i _
    rw [hdot i]
    have : 0 ≤ ∑ y, ((∑ x, gameMatrix G x y * C.u x i) - α * C.v y i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  have hY : ∑ y, ∑ i, ((∑ x, gameMatrix G x y * C.u x i) - α * C.v y i) ^ 2 ≤
      ∑ i, (M *ᵥ x44_stack C i) ⬝ᵥ (M *ᵥ x44_stack C i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro i _
    rw [hdot i]
    have : 0 ≤ ∑ x, ((∑ y, gameMatrix G x y * C.v y i) - α * C.u x i) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  exact ⟨hX.trans (hnorm.trans hfin), hY.trans (hnorm.trans hfin)⟩
