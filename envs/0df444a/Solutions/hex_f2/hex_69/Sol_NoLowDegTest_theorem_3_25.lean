-- Prove2me | solution 1 for NoLowDegTest.theorem_3_25
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:36:19.179286+00:00
-- url     : https://prove2.me/submissions/db4adc6b-f9d9-4618-821e-1788cb83804a

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_08.hex_c0.Def_NoLowDegTest_Degree2
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Theorems.hex_bd.hex_03.Thm_NoLowDegTest_lemma_3_19
import Theorems.hex_97.hex_27.Thm_NoLowDegTest_fact_3_20
import Theorems.hex_30.hex_32.Thm_NoLowDegTest_fact_3_21

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Matrix ComplexOrder

open NoLowDegTest

namespace TNTool

open Polynomial

/-- Sum of the absolute real parts of the roots of a complex polynomial. -/
noncomputable def tnr (p : ℂ[X]) : ℝ := (p.roots.map (fun z => |z.re|)).sum

lemma tnr_mul {p r : ℂ[X]} (hp : p ≠ 0) (hr : r ≠ 0) : tnr (p * r) = tnr p + tnr r := by
  unfold tnr
  rw [Polynomial.roots_mul (mul_ne_zero hp hr), Multiset.map_add, Multiset.sum_add]

lemma tnr_X_pow (n : ℕ) : tnr ((X : ℂ[X]) ^ n) = 0 := by
  unfold tnr
  rw [Polynomial.roots_X_pow, Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul,
    Multiset.sum_singleton, Complex.zero_re, abs_zero, smul_zero]

lemma traceNorm_eq_sum_abs {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.IsHermitian) : traceNorm A = ∑ i, |hA.eigenvalues i| := by
  unfold traceNorm
  have hB := isHermitian_conjTranspose_mul_self A
  have h1 : Aᴴ * A = cfc (fun x : ℝ => x ^ 2) A := by
    rw [cfc_pow_id A 2 hA.isSelfAdjoint, sq, hA.eq]
  have h2 : (Aᴴ * A).charpoly.roots =
      Multiset.map (fun i => ((hA.eigenvalues i ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [h1, hA.charpoly_cfc_eq, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C]
      rw [Multiset.bind_singleton]
      rfl
    · rw [Finset.prod_ne_zero_iff]
      exact fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [hB.roots_charpoly_eq_eigenvalues] at h2
  have h4 := congrArg (fun s => (s.map (fun z : ℂ => Real.sqrt (RCLike.re z))).sum) h2
  simp only [Multiset.map_map, Function.comp_def, RCLike.re_to_complex,
    Complex.ofReal_re] at h4
  simp only [Finset.sum_eq_multiset_sum]
  refine h4.trans ?_
  congr 1
  apply Multiset.map_congr rfl
  intro i _
  exact Real.sqrt_sq_eq_abs _

lemma traceNorm_eq_tnr {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.IsHermitian) : traceNorm A = tnr A.charpoly := by
  rw [traceNorm_eq_sum_abs A hA, tnr, hA.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def]
  rw [Finset.sum_eq_multiset_sum]
  congr 1

lemma traceNorm_reindex {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (e : κ ≃ κ') (A : Matrix κ κ ℂ) (hA : A.IsHermitian) :
    traceNorm (Matrix.reindex e e A) = traceNorm A := by
  have hA' : (Matrix.reindex e e A).IsHermitian := by
    simp only [Matrix.reindex_apply]
    exact hA.submatrix _
  rw [traceNorm_eq_tnr _ hA', traceNorm_eq_tnr _ hA, Matrix.charpoly_reindex]

/-- Trace norm of a block-diagonal Hermitian matrix with respect to a predicate. -/
lemma traceNorm_two_block {X : Type*} [Fintype X] [DecidableEq X] (A : Matrix X X ℂ)
    (hA : A.IsHermitian) (P : X → Prop) [DecidablePred P]
    (hblk : ∀ x y, P x → ¬ P y → A x y = 0) :
    traceNorm A = traceNorm (A.submatrix (Subtype.val : {x // P x} → X) Subtype.val) +
      traceNorm (A.submatrix (Subtype.val : {x // ¬ P x} → X) Subtype.val) := by
  set e : {x // P x} ⊕ {x // ¬ P x} ≃ X := Equiv.sumCompl P
  have h1 : traceNorm A = traceNorm (Matrix.reindex e.symm e.symm A) :=
    (traceNorm_reindex e.symm A hA).symm
  have hblk2 : ∀ x y, ¬ P x → P y → A x y = 0 := by
    intro x y hx hy
    have := hblk y x hy hx
    have h := congrFun (congrFun hA.eq x) y
    rw [Matrix.conjTranspose_apply, this, star_zero] at h
    exact h.symm
  have h2 : Matrix.reindex e.symm e.symm A = Matrix.fromBlocks
      (A.submatrix (Subtype.val : {x // P x} → X) Subtype.val) 0
      (A.submatrix (Subtype.val : {x // ¬ P x} → X) (Subtype.val : {x // P x} → X))
      (A.submatrix (Subtype.val : {x // ¬ P x} → X) Subtype.val) := by
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · simp [e, Matrix.reindex_apply]
    · simp only [e, Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      exact hblk _ _ a.2 b.2
    · simp [e, Matrix.reindex_apply]
    · simp [e, Matrix.reindex_apply]
  have hA1 : (A.submatrix (Subtype.val : {x // P x} → X) Subtype.val).IsHermitian := hA.submatrix _
  have hA2 : (A.submatrix (Subtype.val : {x // ¬ P x} → X) Subtype.val).IsHermitian :=
    hA.submatrix _
  have hA' : (Matrix.reindex e.symm e.symm A).IsHermitian := by
    simp only [Matrix.reindex_apply]
    exact hA.submatrix _
  rw [h1, traceNorm_eq_tnr _ hA', traceNorm_eq_tnr _ hA1, traceNorm_eq_tnr _ hA2, h2,
    Matrix.charpoly_fromBlocks_zero₁₂]
  exact tnr_mul (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero

/-- Isometric conjugation preserves the trace norm of a Hermitian matrix. -/
lemma traceNorm_conj_isometry {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (W : Matrix Y X ℂ) (hW : Wᴴ * W = 1) (B : Matrix X X ℂ)
    (hB : B.IsHermitian) : traceNorm (W * B * Wᴴ) = traceNorm B := by
  have hH : (W * B * Wᴴ).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hB.eq, Matrix.mul_assoc]
  rw [traceNorm_eq_tnr _ hH, traceNorm_eq_tnr _ hB]
  have h := Matrix.charpoly_mul_comm' W (B * Wᴴ)
  rw [Matrix.mul_assoc B, hW, Matrix.mul_one, ← Matrix.mul_assoc] at h
  have h' := congrArg tnr h
  rw [tnr_mul (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero,
    tnr_mul (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic _).ne_zero,
    tnr_X_pow, tnr_X_pow] at h'
  linarith

/-- The inclusion isometry of a subtype. -/
def incl {X : Type*} [DecidableEq X] (P : X → Prop) : Matrix X {x // P x} ℂ :=
  fun x y => if x = y.1 then 1 else 0

lemma incl_isometry {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P] :
    (incl P)ᴴ * incl P = 1 := by
  ext a b
  simp only [incl, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a.1]
  · by_cases h : a = b
    · subst h; simp
    · have : ¬ a.1 = b.1 := fun h' => h (Subtype.ext h')
      simp [this, h]
  · intro x _ hx
    have : ¬ x = a.1 := hx
    simp [this]
  · simp

lemma incl_mul_apply {X Z : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (M : Matrix {x // P x} Z ℂ) (x : X) (b : Z) :
    (incl P * M) x b = if hx : P x then M ⟨x, hx⟩ b else 0 := by
  rw [Matrix.mul_apply]
  by_cases hx : P x
  · rw [dif_pos hx, Finset.sum_eq_single ⟨x, hx⟩]
    · simp [incl]
    · intro c _ hc
      have : ¬ x = c.1 := fun h' => hc (Subtype.ext h'.symm)
      simp [incl, this]
    · simp
  · rw [dif_neg hx]
    apply Finset.sum_eq_zero
    intro c _
    have : ¬ x = c.1 := fun h' => hx (h' ▸ c.2)
    simp [incl, this]

lemma mul_incl_conj_apply {X Z : Type*} [Fintype X] [DecidableEq X] (P : X → Prop)
    [DecidablePred P] (N : Matrix Z {x // P x} ℂ) (a : Z) (y : X) :
    (N * (incl P)ᴴ) a y = if hy : P y then N a ⟨y, hy⟩ else 0 := by
  rw [Matrix.mul_apply]
  by_cases hy : P y
  · rw [dif_pos hy, Finset.sum_eq_single ⟨y, hy⟩]
    · simp [incl]
    · intro c _ hc
      have : ¬ y = c.1 := fun h' => hc (Subtype.ext h'.symm)
      simp [incl, this]
    · simp
  · rw [dif_neg hy]
    apply Finset.sum_eq_zero
    intro c _
    have : ¬ y = c.1 := fun h' => hy (h' ▸ c.2)
    simp [incl, this]

/-- Compressing by a diagonal projection: trace norm of the compression equals that of the
submatrix. -/
lemma traceNorm_compress {X : Type*} [Fintype X] [DecidableEq X] (D : Matrix X X ℂ)
    (hD : D.IsHermitian) (P : X → Prop) [DecidablePred P] :
    traceNorm (Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0) * D *
        Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0)) =
      traceNorm (D.submatrix (Subtype.val : {x // P x} → X) Subtype.val) := by
  have key := traceNorm_conj_isometry (incl P) (incl_isometry P)
    (D.submatrix (Subtype.val : {x // P x} → X) Subtype.val) (hD.submatrix _)
  rw [← key]
  congr 1
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_incl_conj_apply]
  by_cases hy : P y
  · rw [dif_pos hy, incl_mul_apply]
    by_cases hx : P x
    · simp [hx, hy]
    · simp [hx]
  · simp [hy]

lemma proj_herm {κ : Type*} [Fintype κ] (v : κ → ℂ) : (proj v)ᴴ = proj v := by
  unfold proj
  rw [Matrix.conjTranspose_vecMulVec, star_star]

end TNTool

namespace L322

open TNTool

lemma rho0_herm (m q t : ℕ) [Fact q.Prime] : (rho0 m q t).IsHermitian := by
  unfold Matrix.IsHermitian rho0
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_sum, proj_herm]
  congr 1
  simp

lemma rho1_herm (m q t : ℕ) [Fact q.Prime] : (rho1 m q t).IsHermitian := by
  unfold Matrix.IsHermitian rho1
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_sum, proj_herm]
  congr 1
  simp

lemma blk (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) (X Y : Fin t → (Fin m → ZMod q))
    (hX : (colMat X).rank = t) (hY : ¬ (colMat Y).rank = t) :
    (rho0 m q t - rho1 m q t) X Y = 0 := by
  have h0 : rho0 m q t X Y = 0 := by
    rw [NoLowDegTest.lemma_3_19]
    rw [if_neg, mul_zero]
    rintro ⟨h1, -⟩
    exact hY (NoLowDegTest.fact_3_21 (colMat X) (colMat Y) hX h1).1
  have h1 : rho1 m q t X Y = 0 := by
    rw [(NoLowDegTest.fact_3_20 m q t hm).2 X Y, h0, mul_zero]
  rw [Matrix.sub_apply, h0, h1, sub_zero]

end L322


namespace L323

open TNTool L322

lemma traceNorm_psd {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ κ ℂ)
    (hA : A.PosSemidef) : traceNorm A = (A.trace).re := by
  rw [traceNorm_eq_sum_abs A hA.1, hA.1.trace_eq_sum_eigenvalues]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [abs_of_nonneg (hA.eigenvalues_nonneg i)]
  simp

lemma diag_conj_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (D : Matrix κ κ ℂ)
    (hD : D.IsHermitian) (i : κ) :
    ((star (hD.eigenvectorUnitary : Matrix κ κ ℂ)) * D * (hD.eigenvectorUnitary : Matrix κ κ ℂ)) i i =
      (hD.eigenvalues i : ℂ) := by
  have h := hD.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at h
  rw [h]
  simp

lemma traceNorm_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ] (A B : Matrix κ κ ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    traceNorm (A - B) ≤ (A.trace).re + (B.trace).re := by
  have hD : (A - B).IsHermitian := hA.1.sub hB.1
  set U : Matrix κ κ ℂ := (hD.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem (hD.eigenvectorUnitary).2
  have hA' : (star U * A * U).PosSemidef := by
    have := hA.conjTranspose_mul_mul_same U
    rwa [Matrix.star_eq_conjTranspose]
  have hB' : (star U * B * U).PosSemidef := by
    have := hB.conjTranspose_mul_mul_same U
    rwa [Matrix.star_eq_conjTranspose]
  rw [traceNorm_eq_sum_abs _ hD]
  have htrA : (A.trace).re = ∑ i, ((star U * A * U) i i).re := by
    rw [← Complex.re_sum]
    congr 1
    have : (star U * A * U).trace = A.trace := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    rw [← this]
    rfl
  have htrB : (B.trace).re = ∑ i, ((star U * B * U) i i).re := by
    rw [← Complex.re_sum]
    congr 1
    have : (star U * B * U).trace = B.trace := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    rw [← this]
    rfl
  rw [htrA, htrB, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have e : (hD.eigenvalues i : ℂ) = (star U * A * U) i i - (star U * B * U) i i := by
    rw [← diag_conj_eq (A - B) hD i, Matrix.mul_sub, Matrix.sub_mul]
    rfl
  have ha := hA'.diag_nonneg (i := i)
  have hb := hB'.diag_nonneg (i := i)
  have hare : 0 ≤ ((star U * A * U) i i).re := (Complex.nonneg_iff.mp ha).1
  have hbre : 0 ≤ ((star U * B * U) i i).re := (Complex.nonneg_iff.mp hb).1
  have hre : hD.eigenvalues i = ((star U * A * U) i i).re - ((star U * B * U) i i).re := by
    have := congrArg Complex.re e
    simpa using this
  rw [hre]
  rw [abs_le]
  constructor <;> linarith

lemma card_rel_le {q : ℕ} [Fact q.Prime] {J W : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup W] [Module (ZMod q) W] [DecidableEq W]
    (c : J → ZMod q) (j0 : J) (hc : c j0 ≠ 0) (S : Finset (J → W)) (T : Finset W)
    (hS : ∀ X ∈ S, ∑ j, c j • X j = 0) (hT : ∀ X ∈ S, ∀ j, X j ∈ T) :
    S.card ≤ T.card ^ (Fintype.card J - 1) := by
  classical
  let f : (J → W) → ({j // j ≠ j0} → W) := fun X j => X j.1
  have hinj : Set.InjOn f S := by
    intro X hX X' hX' h
    funext j
    by_cases hj : j = j0
    · subst hj
      have h1 := hS X hX
      have h2 := hS X' hX'
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h1 h2
      have hrest : ∑ x ∈ Finset.univ.erase j, c x • X x =
          ∑ x ∈ Finset.univ.erase j, c x • X' x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' : x ≠ j := Finset.ne_of_mem_erase hx
        have := congrFun h ⟨x, hx'⟩
        simp only [f] at this
        rw [this]
      rw [hrest] at h1
      have h3 : c j • X j = c j • X' j := add_right_cancel (h1.trans h2.symm)
      exact smul_right_injective W hc h3
    · have := congrFun h ⟨j, hj⟩
      simpa [f] using this
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Fintype.piFinset (fun _ : {j // j ≠ j0} => T)).card := by
        apply Finset.card_le_card
        intro Y hY
        simp only [Finset.mem_image] at hY
        obtain ⟨X, hX, rfl⟩ := hY
        rw [Fintype.mem_piFinset]
        intro j
        exact hT X hX j.1
    _ = T.card ^ (Fintype.card J - 1) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
        congr 1
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

lemma colMat_transpose {m q t : ℕ} (X : Fin t → (Fin m → ZMod q)) : (colMat X)ᵀ = X := by
  funext j r
  rfl

lemma rank_lt_imp {m q t : ℕ} [Fact q.Prime] (X : Fin t → (Fin m → ZMod q))
    (h : (colMat X).rank < t) : ∃ c : Fin t → ZMod q, c ≠ 0 ∧ ∑ j, c j • X j = 0 := by
  by_contra hcon
  push Not at hcon
  have hli : LinearIndependent (ZMod q) X := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hgi
    exact hcon g (fun h0 => hgi (by rw [h0]; rfl)) hg
  have : (colMat X).rank = t := by
    have e : (colMat X).col = X := by
      funext j r
      rfl
    rw [Matrix.rank_eq_finrank_span_cols, e, finrank_span_eq_card hli, Fintype.card_fin]
  omega

lemma card_rankdef_le (m q t : ℕ) [Fact q.Prime] (S : Finset (Fin m → ZMod q)) :
    (Finset.univ.filter fun X : Fin t → (Fin m → ZMod q) =>
        (∀ j, X j ∈ S) ∧ (colMat X).rank < t).card ≤ (q ^ t - 1) * S.card ^ (t - 1) := by
  classical
  set F := Finset.univ.filter fun X : Fin t → (Fin m → ZMod q) =>
    (∀ j, X j ∈ S) ∧ (colMat X).rank < t
  set Cs := Finset.univ.filter fun c : Fin t → ZMod q => c ≠ 0
  have hsub : F ⊆ Cs.biUnion (fun c => Finset.univ.filter fun X : Fin t → (Fin m → ZMod q) =>
      (∀ j, X j ∈ S) ∧ ∑ j, c j • X j = 0) := by
    intro X hX
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hX
    obtain ⟨c, hc, hsum⟩ := rank_lt_imp X hX.2
    simp only [Finset.mem_biUnion, Cs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨c, hc, hX.1, hsum⟩
  have hcard : ∀ c ∈ Cs, (Finset.univ.filter fun X : Fin t → (Fin m → ZMod q) =>
      (∀ j, X j ∈ S) ∧ ∑ j, c j • X j = 0).card ≤ S.card ^ (t - 1) := by
    intro c hc
    simp only [Cs, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨j0, hj0⟩ : ∃ j0, c j0 ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    have := card_rel_le c j0 hj0 (Finset.univ.filter fun X : Fin t → (Fin m → ZMod q) =>
        (∀ j, X j ∈ S) ∧ ∑ j, c j • X j = 0) S
      (fun X hX => (Finset.mem_filter.mp hX).2.2) (fun X hX j => (Finset.mem_filter.mp hX).2.1 j)
    simpa [Fintype.card_fin] using this
  have h2 : Cs.card = q ^ t - 1 := by
    have : Cs = Finset.univ.erase 0 := by
      ext c
      simp [Cs]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
  calc F.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ c ∈ Cs, _ := Finset.card_biUnion_le
    _ ≤ ∑ c ∈ Cs, S.card ^ (t - 1) := Finset.sum_le_sum hcard
    _ = (q ^ t - 1) * S.card ^ (t - 1) := by rw [Finset.sum_const, smul_eq_mul, h2]

open Classical in
lemma card_hyp_le (m q : ℕ) [Fact q.Prime] (v : Fin m → ZMod q) (hv : v ≠ 0) :
    (Finset.univ.filter fun x : Fin m → ZMod q => x ∈ hyperplane v).card ≤ q ^ (m - 1) := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have := card_rel_le (W := ZMod q) v i0 hi0
    (Finset.univ.filter fun x : Fin m → ZMod q => x ∈ hyperplane v) Finset.univ
    (fun x hx => by
      have h := (Finset.mem_filter.mp hx).2
      simp only [hyperplane, Set.mem_ofPred_eq, dotProduct] at h
      rw [← h]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_eq_mul, mul_comm])
    (fun x _ j => Finset.mem_univ _)
  simpa [ZMod.card, Fintype.card_fin] using this

lemma mem_hyp_iff_ker {m q t : ℕ} [Fact q.Prime] (X : Fin t → (Fin m → ZMod q))
    (v : Fin m → ZMod q) :
    (∀ j, X j ∈ hyperplane v) ↔ v ∈ LinearMap.ker ((colMat X)ᵀ).mulVecLin := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, hyperplane, Set.mem_ofPred_eq,
    colMat_transpose]
  constructor
  · intro h
    funext j
    exact h j
  · intro h j
    exact congrFun h j

open Classical in
lemma card_ker (m q t : ℕ) [Fact q.Prime] (X : Fin t → (Fin m → ZMod q))
    (hX : (colMat X).rank = t) :
    (Finset.univ.filter fun v : Fin m → ZMod q => ∀ j, X j ∈ hyperplane v).card = q ^ (m - t) := by
  set L := ((colMat X)ᵀ).mulVecLin
  have hrank : Module.finrank (ZMod q) (LinearMap.range L) = t := by
    have := Matrix.rank_transpose (colMat X)
    rw [hX] at this
    exact this
  have hker : Module.finrank (ZMod q) (LinearMap.ker L) = m - t := by
    have := LinearMap.finrank_range_add_finrank_ker L
    rw [hrank, Module.finrank_fin_fun] at this
    omega
  have hcard : Fintype.card (LinearMap.ker L) = q ^ (m - t) := by
    rw [Module.card_eq_pow_finrank (K := ZMod q), ZMod.card, hker]
  rw [← hcard, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun v => mem_hyp_iff_ker X v))

/-- Equal column spaces give equal hyperplane conditions. -/
lemma hyp_iff_of_range {m q t : ℕ} [Fact q.Prime] (X Y : Fin t → (Fin m → ZMod q))
    (hr : LinearMap.range (colMat X).mulVecLin = LinearMap.range (colMat Y).mulVecLin)
    (v : Fin m → ZMod q) : (∀ j, X j ∈ hyperplane v) ↔ (∀ j, Y j ∈ hyperplane v) := by
  have key : ∀ Z : Fin t → (Fin m → ZMod q), (∀ j, Z j ∈ hyperplane v) ↔
      ∀ w ∈ LinearMap.range (colMat Z).mulVecLin, w ⬝ᵥ v = 0 := by
    intro Z
    constructor
    · intro h w hw
      obtain ⟨u, rfl⟩ := hw
      rw [Matrix.mulVecLin_apply, dotProduct_comm, Matrix.dotProduct_mulVec]
      have : v ᵥ* colMat Z = 0 := by
        funext j
        have := h j
        simp only [hyperplane, Set.mem_ofPred_eq] at this
        rw [dotProduct_comm] at this
        simpa [Matrix.vecMul, colMat, dotProduct] using this
      rw [this, zero_dotProduct]
    · intro h j
      have hw : Z j ∈ LinearMap.range (colMat Z).mulVecLin := by
        refine ⟨Pi.single j 1, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
        funext r
        rfl
      exact h _ hw
  rw [key X, key Y, hr]

lemma rho0_diag (m q t : ℕ) [Fact q.Prime] (X : Fin t → (Fin m → ZMod q)) :
    rho0 m q t X X = ((q : ℂ) ^ (m * t))⁻¹ := by
  rw [NoLowDegTest.lemma_3_19, if_pos ⟨rfl, rfl⟩, mul_one]

open Classical in
lemma rho1_full (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) (X Y : Fin t → (Fin m → ZMod q))
    (hX : (colMat X).rank = t) :
    rho1 m q t X Y =
      (q : ℂ) ^ t * ((((q : ℂ) ^ m - 1)⁻¹) * ((q : ℂ) ^ (m - t) - 1)) * rho0 m q t X Y := by
  rw [(NoLowDegTest.fact_3_20 m q t hm).2 X Y]
  by_cases h0 : rho0 m q t X Y = 0
  · rw [h0, mul_zero, mul_zero]
  · have hc : colMat X * (colMat X)ᵀ = colMat Y * (colMat Y)ᵀ := by
      have h := h0
      rw [NoLowDegTest.lemma_3_19] at h
      by_contra hne
      apply h
      rw [if_neg (fun h' => hne h'.1), mul_zero]
    have hr := (NoLowDegTest.fact_3_21 (colMat X) (colMat Y) hX hc).2
    have hsum : ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
        (if ∀ j, X j ∈ hyperplane v then (1:ℂ) else 0) *
          (if ∀ j, Y j ∈ hyperplane v then (1:ℂ) else 0) = (q : ℂ) ^ (m - t) - 1 := by
      have e1 : ∀ v, (if ∀ j, X j ∈ hyperplane v then (1:ℂ) else 0) *
          (if ∀ j, Y j ∈ hyperplane v then (1:ℂ) else 0) =
          if ∀ j, X j ∈ hyperplane v then (1:ℂ) else 0 := by
        intro v
        by_cases hv : ∀ j, X j ∈ hyperplane v
        · rw [if_pos hv, if_pos ((hyp_iff_of_range X Y hr v).mp hv), mul_one]
        · rw [if_neg hv, zero_mul]
      simp only [e1]
      rw [Finset.sum_boole, Finset.filter_filter]
      have hcount : (Finset.univ.filter fun v : Fin m → ZMod q =>
          v ≠ 0 ∧ ∀ j, X j ∈ hyperplane v).card = q ^ (m - t) - 1 := by
        have e2 : (Finset.univ.filter fun v : Fin m → ZMod q => v ≠ 0 ∧ ∀ j, X j ∈ hyperplane v) =
            (Finset.univ.filter fun v : Fin m → ZMod q => ∀ j, X j ∈ hyperplane v).erase 0 := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        rw [e2, Finset.card_erase_of_mem, card_ker m q t X hX]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => dotProduct_zero (X j)⟩
      rw [hcount]
      have hpos : 1 ≤ q ^ (m - t) := Nat.one_le_pow _ _ (Nat.Prime.pos Fact.out)
      push_cast [hpos]
      ring
    rw [hsum]

lemma traceNorm_zero' {κ : Type*} [Fintype κ] [DecidableEq κ] :
    traceNorm (0 : Matrix κ κ ℂ) = 0 := by
  rw [traceNorm_psd _ Matrix.PosSemidef.zero]
  simp

lemma rho0_psd (m q t : ℕ) [Fact q.Prime] : (rho0 m q t).PosSemidef := by
  unfold rho0
  apply Matrix.PosSemidef.smul
  · apply Matrix.posSemidef_sum
    intro Q _
    apply Matrix.posSemidef_sum
    intro ℓ _
    exact Matrix.posSemidef_vecMulVec_self_star _
  · have : ((q : ℂ) ^ (m * m + m))⁻¹ = (((q : ℝ) ^ (m * m + m))⁻¹ : ℝ) := by push_cast; rfl
    rw [this]
    exact Complex.zero_le_real.mpr (by positivity)

lemma rho1_psd (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) : (rho1 m q t).PosSemidef := by
  unfold rho1
  apply Matrix.PosSemidef.smul
  · apply Matrix.posSemidef_sum
    intro v _
    apply Matrix.posSemidef_sum
    intro Q _
    apply Matrix.posSemidef_sum
    intro ℓ _
    exact Matrix.posSemidef_vecMulVec_self_star _
  · have hq : (1 : ℝ) ≤ (q : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
    have : (((q : ℂ) ^ m - 1) * (q : ℂ) ^ (m * m + m))⁻¹ =
        (((((q : ℝ) ^ m - 1) * (q : ℝ) ^ (m * m + m))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Complex.zero_le_real.mpr (by
      apply inv_nonneg.mpr
      apply mul_nonneg (by linarith) (by positivity))

lemma diag_herm {κ : Type*} [Fintype κ] [DecidableEq κ] (P : κ → Prop) [DecidablePred P] :
    (Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0))ᴴ =
      Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext x
  by_cases h : P x <;> simp [h]

lemma compress_psd {κ : Type*} [Fintype κ] [DecidableEq κ] (P : κ → Prop) [DecidablePred P]
    (A : Matrix κ κ ℂ) (hA : A.PosSemidef) :
    (Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0) * A *
      Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0)).PosSemidef := by
  have := hA.conjTranspose_mul_mul_same (Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0))
  rwa [diag_herm] at this

lemma compress_diag {κ : Type*} [Fintype κ] [DecidableEq κ] (P : κ → Prop) [DecidablePred P]
    (A : Matrix κ κ ℂ) (x : κ) :
    (Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0) * A *
      Matrix.diagonal (fun x => if P x then (1 : ℂ) else 0)) x x = if P x then A x x else 0 := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : P x <;> simp [h]

lemma PiEq_eq (m q t : ℕ) : PiEq m q t = Matrix.diagonal
    (fun X : Fin t → (Fin m → ZMod q) => if (colMat X).rank = t then (1 : ℂ) else 0) := rfl

lemma PiLt_eq (m q t : ℕ) : PiLt m q t = Matrix.diagonal
    (fun X : Fin t → (Fin m → ZMod q) => if ¬ (colMat X).rank = t then (1 : ℂ) else 0) := by
  unfold PiLt
  rw [PiEq_eq, ← Matrix.diagonal_one, Matrix.diagonal_sub]
  congr 1
  funext X
  by_cases h : (colMat X).rank = t <;> simp [h]

lemma part1 (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    traceNorm (PiEq m q t * (rho0 m q t - rho1 m q t) * PiEq m q t) ≤
      (q : ℝ) ^ ((t : ℤ) - m) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hqpos : (0 : ℝ) < q := by linarith
  by_cases htm : t ≤ m
  · set c : ℝ := ((q : ℝ) ^ t - 1) / ((q : ℝ) ^ m - 1) with hcdef
    have hqm : (1 : ℝ) < (q : ℝ) ^ m := one_lt_pow₀ (by linarith) (by omega)
    have hqt : (1 : ℝ) ≤ (q : ℝ) ^ t := one_le_pow₀ (by linarith)
    have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
    have hcc : ((c : ℝ) : ℂ) =
        1 - (q : ℂ) ^ t * ((((q : ℂ) ^ m - 1)⁻¹) * ((q : ℂ) ^ (m - t) - 1)) := by
      have hne : (q : ℂ) ^ m - 1 ≠ 0 := by
        intro h
        have h' : ((q : ℝ) ^ m - 1 : ℝ) = 0 := by exact_mod_cast h
        linarith
      have hpow : (q : ℂ) ^ t * (q : ℂ) ^ (m - t) = (q : ℂ) ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' htm]
      rw [hcdef]
      push_cast
      field_simp
      linear_combination hpow
    have hid : PiEq m q t * (rho0 m q t - rho1 m q t) * PiEq m q t =
        ((c : ℝ) : ℂ) • (PiEq m q t * rho0 m q t * PiEq m q t) := by
      ext X Y
      simp only [PiEq_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
        smul_eq_mul, Matrix.sub_apply]
      by_cases hX : (colMat X).rank = t
      · by_cases hY : (colMat Y).rank = t
        · rw [if_pos hX, if_pos hY, rho1_full m q t hm X Y hX, hcc]
          ring
        · rw [if_neg hY]
          ring
      · rw [if_neg hX]
        ring
    have hpsd : (PiEq m q t * rho0 m q t * PiEq m q t).PosSemidef := by
      rw [PiEq_eq]
      exact compress_psd _ _ (rho0_psd m q t)
    have hpsd2 : (((c : ℝ) : ℂ) • (PiEq m q t * rho0 m q t * PiEq m q t)).PosSemidef :=
      hpsd.smul (Complex.zero_le_real.mpr hc0)
    rw [hid, traceNorm_psd _ hpsd2, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have htr : (Matrix.trace (PiEq m q t * rho0 m q t * PiEq m q t)).re ≤ 1 := by
      unfold Matrix.trace
      rw [Complex.re_sum]
      simp only [Matrix.diag_apply, PiEq_eq, compress_diag, rho0_diag]
      calc ∑ X : Fin t → (Fin m → ZMod q),
            (if (colMat X).rank = t then ((q : ℂ) ^ (m * t))⁻¹ else 0).re
          ≤ ∑ X : Fin t → (Fin m → ZMod q), ((q : ℝ) ^ (m * t))⁻¹ := by
            apply Finset.sum_le_sum
            intro X _
            split_ifs
            · have : ((q : ℂ) ^ (m * t))⁻¹ = (((q : ℝ) ^ (m * t))⁻¹ : ℝ) := by push_cast; rfl
              rw [this, Complex.ofReal_re]
            · simp only [Complex.zero_re]
              positivity
        _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
              ZMod.card, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            rw [← pow_mul]
            field_simp
    calc c * (Matrix.trace (PiEq m q t * rho0 m q t * PiEq m q t)).re ≤ c * 1 :=
          mul_le_mul_of_nonneg_left htr hc0
      _ = c := mul_one c
      _ ≤ (q : ℝ) ^ ((t : ℤ) - m) := by
          rw [zpow_sub₀ (by positivity), zpow_natCast, zpow_natCast, hcdef]
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          have : (q : ℝ) ^ t ≤ (q : ℝ) ^ m := pow_le_pow_right₀ (by linarith) htm
          nlinarith
  · have hz : PiEq m q t = 0 := by
      rw [PiEq_eq]
      ext X Y
      simp only [Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs with h1 h2
      · exfalso
        have := Matrix.rank_le_card_height (colMat X)
        rw [h2, Fintype.card_fin] at this
        omega
      · rfl
      · rfl
    rw [hz, Matrix.zero_mul, Matrix.mul_zero, traceNorm_zero']
    positivity

lemma rank_le_t {m q t : ℕ} [Fact q.Prime] (X : Fin t → (Fin m → ZMod q)) : (colMat X).rank ≤ t := by
  have := Matrix.rank_le_card_width (colMat X)
  rwa [Fintype.card_fin] at this

/-- Count of rank-deficient tuples with columns in `S`. -/
lemma card_rankdef_le' (m q t : ℕ) [Fact q.Prime] (S : Finset (Fin m → ZMod q)) :
    ((Finset.univ.filter fun X : Fin t → (Fin m → ZMod q) =>
        (∀ j, X j ∈ S) ∧ ¬ (colMat X).rank = t).card : ℝ) ≤
      ((q : ℝ) ^ t - 1) * (S.card : ℝ) ^ (t - 1) := by
  have h := card_rankdef_le m q t S
  have e : (Finset.univ.filter fun X : Fin t → (Fin m → ZMod q) =>
        (∀ j, X j ∈ S) ∧ ¬ (colMat X).rank = t) =
      (Finset.univ.filter fun X : Fin t → (Fin m → ZMod q) =>
        (∀ j, X j ∈ S) ∧ (colMat X).rank < t) := by
    apply Finset.filter_congr
    intro X _
    have := rank_le_t X
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, lt_of_le_of_ne this h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ne_of_lt h2⟩
  rw [e]
  have hq1 : 1 ≤ q ^ t := Nat.one_le_pow _ _ (Nat.Prime.pos Fact.out)
  have : ((q ^ t - 1) * S.card ^ (t - 1) : ℕ) = (((q : ℝ) ^ t - 1) * (S.card : ℝ) ^ (t - 1) : ℝ) := by
    push_cast [hq1]
    ring
  rw [← this]
  exact_mod_cast h

lemma ineq0 (x : ℝ) (hx : 1 ≤ x) (m t : ℕ) :
    (x ^ t - 1) * (x ^ m) ^ (t - 1) * (x ^ (m * t))⁻¹ ≤ x ^ ((t : ℤ) - m) := by
  have hx0 : 0 < x := by linarith
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [pow_zero, sub_self, zero_mul]
    positivity
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [zpow_sub₀ hx0.ne', zpow_natCast, zpow_natCast, Nat.add_sub_cancel, ← pow_mul]
    have e : x ^ (m * (s + 1)) = x ^ (m * s) * x ^ m := by rw [mul_add, mul_one, pow_add]
    rw [e, mul_inv, ← mul_assoc]
    have h1 : 0 < x ^ (m * s) := by positivity
    have h2 : 0 < x ^ m := by positivity
    rw [mul_assoc (x ^ (s + 1) - 1), mul_inv_cancel₀ h1.ne', mul_one, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma ineq1 (x : ℝ) (hx : 2 ≤ x) (m t : ℕ) (hm : 1 ≤ m) :
    x ^ t * ((x ^ m - 1)⁻¹ * ((x ^ m - 1) * ((x ^ t - 1) * (x ^ (m - 1)) ^ (t - 1)) *
      (x ^ (m * t))⁻¹)) ≤ x * x ^ ((t : ℤ) - m) := by
  have hx0 : 0 < x := by linarith
  have hxm : 1 < x ^ m := one_lt_pow₀ (by linarith) (by omega)
  rw [← mul_assoc ((x ^ m - 1)⁻¹), ← mul_assoc ((x ^ m - 1)⁻¹), inv_mul_cancel₀ (by linarith),
    one_mul]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp only [pow_zero, sub_self, zero_mul, mul_zero]
    positivity
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [zpow_sub₀ hx0.ne', zpow_natCast, zpow_natCast, Nat.add_sub_cancel, Nat.add_sub_cancel,
      ← pow_mul]
    have e : x ^ ((n + 1) * (s + 1)) = x ^ (n * s) * x ^ (n + 1) * x ^ s := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring
    rw [e]
    have h1 : 0 < x ^ (n * s) := by positivity
    have h2 : 0 < x ^ (n + 1) := by positivity
    have h3 : 0 < x ^ s := by positivity
    rw [div_eq_mul_inv]
    have key : x ^ (s + 1) * ((x ^ (s + 1) - 1) * x ^ (n * s) * (x ^ (n * s) * x ^ (n + 1) * x ^ s)⁻¹) =
        x * x ^ s * (x ^ (s + 1) - 1) * (x ^ (n + 1))⁻¹ * (x ^ s)⁻¹ := by
      field_simp
      ring
    rw [key]
    have h4 : x * x ^ s * (x ^ (s + 1) - 1) * (x ^ (n + 1))⁻¹ * (x ^ s)⁻¹ =
        x * (x ^ (s + 1) - 1) * (x ^ (n + 1))⁻¹ := by
      field_simp
    rw [h4, mul_assoc x]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma part2 (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    traceNorm (PiLt m q t * (rho0 m q t - rho1 m q t) * PiLt m q t) ≤
      ((q : ℝ) + 1) * (q : ℝ) ^ ((t : ℤ) - m) := by
  classical
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hqpos : (0 : ℝ) < q := by linarith
  rw [Matrix.mul_sub, Matrix.sub_mul]
  have hA : (PiLt m q t * rho0 m q t * PiLt m q t).PosSemidef := by
    rw [PiLt_eq]; exact compress_psd _ _ (rho0_psd m q t)
  have hB : (PiLt m q t * rho1 m q t * PiLt m q t).PosSemidef := by
    rw [PiLt_eq]; exact compress_psd _ _ (rho1_psd m q t hm)
  refine (traceNorm_sub_le _ _ hA hB).trans ?_
  -- trace of the ρ0 block
  have hcR : ((q : ℂ) ^ (m * t))⁻¹ = (((q : ℝ) ^ (m * t))⁻¹ : ℝ) := by push_cast; rfl
  have htr0 : (Matrix.trace (PiLt m q t * rho0 m q t * PiLt m q t)).re =
      ((Finset.univ.filter fun X : Fin t → (Fin m → ZMod q) =>
        (∀ j, X j ∈ (Finset.univ : Finset (Fin m → ZMod q))) ∧ ¬ (colMat X).rank = t).card : ℝ) *
        ((q : ℝ) ^ (m * t))⁻¹ := by
    unfold Matrix.trace
    rw [Complex.re_sum, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    rw [Matrix.diag_apply, PiLt_eq, compress_diag]
    by_cases h : (colMat X).rank = t
    · have hn : ¬ ((∀ j, X j ∈ (Finset.univ : Finset (Fin m → ZMod q))) ∧
          ¬ (colMat X).rank = t) := fun h' => h'.2 h
      rw [if_neg (not_not.mpr h), if_neg hn]
      simp
    · have hy : (∀ j, X j ∈ (Finset.univ : Finset (Fin m → ZMod q))) ∧ ¬ (colMat X).rank = t :=
        ⟨fun j => Finset.mem_univ _, h⟩
      rw [if_pos h, if_pos hy, rho0_diag, hcR, Complex.ofReal_re]
      simp
  -- trace of the ρ1 block
  have hρ1 := (NoLowDegTest.fact_3_20 m q t hm).1
  have htr1 : (Matrix.trace (PiLt m q t * rho1 m q t * PiLt m q t)).re =
      (q : ℝ) ^ t * (((q : ℝ) ^ m - 1)⁻¹ *
        ∑ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
          ((Finset.univ.filter fun X : Fin t → (Fin m → ZMod q) =>
            (∀ j, X j ∈ (Finset.univ.filter fun x : Fin m → ZMod q => x ∈ hyperplane v)) ∧
              ¬ (colMat X).rank = t).card : ℝ) * ((q : ℝ) ^ (m * t))⁻¹) := by
    rw [hρ1, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.trace_sum, smul_eq_mul]
    have hc : (q : ℂ) ^ t * ((q : ℂ) ^ m - 1)⁻¹ = (((q : ℝ) ^ t * ((q : ℝ) ^ m - 1)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.re_ofReal_mul, Complex.re_sum, mul_assoc]
    congr 2
    refine Finset.sum_congr rfl (fun v _ => ?_)
    unfold Matrix.trace
    rw [Complex.re_sum, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun X _ => ?_)
    rw [Matrix.diag_apply, PiLt_eq, compress_diag]
    have hiff : (∀ j, X j ⬝ᵥ v = 0) ↔
        (∀ j, X j ∈ (Finset.univ.filter fun x : Fin m → ZMod q => x ∈ hyperplane v)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Iff.rfl
    by_cases h : (colMat X).rank = t
    · have hn : ¬ ((∀ j, X j ∈ (Finset.univ.filter fun x : Fin m → ZMod q => x ∈ hyperplane v)) ∧
          ¬ (colMat X).rank = t) := fun h' => h'.2 h
      rw [if_neg (not_not.mpr h), if_neg hn]
      simp
    · rw [if_pos h]
      simp only [Pvt, Matrix.mul_diagonal, Matrix.diagonal_mul]
      by_cases h2 : ∀ j, X j ⬝ᵥ v = 0
      · have hy : (∀ j, X j ∈ (Finset.univ.filter fun x : Fin m → ZMod q => x ∈ hyperplane v)) ∧
            ¬ (colMat X).rank = t := ⟨hiff.mp h2, h⟩
        rw [if_pos h2, if_pos hy, rho0_diag, hcR, one_mul, mul_one, Complex.ofReal_re]
        simp only [Nat.cast_one, one_mul]
      · have hn : ¬ ((∀ j, X j ∈ (Finset.univ.filter fun x : Fin m → ZMod q => x ∈ hyperplane v)) ∧
            ¬ (colMat X).rank = t) := fun h' => h2 (hiff.mpr h'.1)
        rw [if_neg h2, if_neg hn]
        simp
  have hcardU : ((Finset.univ : Finset (Fin m → ZMod q)).card : ℝ) = (q : ℝ) ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast; rfl
  have hb0 : (Matrix.trace (PiLt m q t * rho0 m q t * PiLt m q t)).re ≤ (q : ℝ) ^ ((t : ℤ) - m) := by
    rw [htr0]
    have hc := card_rankdef_le' m q t (Finset.univ : Finset (Fin m → ZMod q))
    rw [hcardU] at hc
    calc _ ≤ ((q : ℝ) ^ t - 1) * ((q : ℝ) ^ m) ^ (t - 1) * ((q : ℝ) ^ (m * t))⁻¹ :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ _ := ineq0 (q : ℝ) (by linarith) m t
  have hb1 : (Matrix.trace (PiLt m q t * rho1 m q t * PiLt m q t)).re ≤
      (q : ℝ) * (q : ℝ) ^ ((t : ℤ) - m) := by
    rw [htr1]
    have hqt : (1 : ℝ) ≤ (q : ℝ) ^ t := one_le_pow₀ (by linarith)
    have hqm : (1 : ℝ) < (q : ℝ) ^ m := one_lt_pow₀ (by linarith) (by omega)
    have hF : ∀ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
        ((Finset.univ.filter fun X : Fin t → (Fin m → ZMod q) =>
            (∀ j, X j ∈ (Finset.univ.filter fun x : Fin m → ZMod q => x ∈ hyperplane v)) ∧
              ¬ (colMat X).rank = t).card : ℝ) * ((q : ℝ) ^ (m * t))⁻¹ ≤
          ((q : ℝ) ^ t - 1) * ((q : ℝ) ^ (m - 1)) ^ (t - 1) * ((q : ℝ) ^ (m * t))⁻¹ := by
      intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (card_rankdef_le' m q t _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply pow_le_pow_left₀ (by positivity)
      have := card_hyp_le m q v hv0
      exact_mod_cast this
    have hsum := Finset.sum_le_sum hF
    rw [Finset.sum_const] at hsum
    have hcardV : ((Finset.univ.filter fun v : Fin m → ZMod q => v ≠ 0).card : ℝ) =
        (q : ℝ) ^ m - 1 := by
      have : (Finset.univ.filter fun v : Fin m → ZMod q => v ≠ 0) = Finset.univ.erase 0 := by
        ext v; simp
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Nat.cast_sub, hcardU, Nat.cast_one]
      rw [Finset.card_univ]
      exact Fintype.card_pos
    rw [nsmul_eq_mul, hcardV] at hsum
    calc (q : ℝ) ^ t * (((q : ℝ) ^ m - 1)⁻¹ * _) ≤ (q : ℝ) ^ t * (((q : ℝ) ^ m - 1)⁻¹ *
          (((q : ℝ) ^ m - 1) * (((q : ℝ) ^ t - 1) * ((q : ℝ) ^ (m - 1)) ^ (t - 1) *
            ((q : ℝ) ^ (m * t))⁻¹))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left hsum (by
            apply inv_nonneg.mpr; linarith)
      _ = (q : ℝ) ^ t * (((q : ℝ) ^ m - 1)⁻¹ * (((q : ℝ) ^ m - 1) * (((q : ℝ) ^ t - 1) *
            ((q : ℝ) ^ (m - 1)) ^ (t - 1)) * ((q : ℝ) ^ (m * t))⁻¹)) := by ring
      _ ≤ _ := ineq1 (q : ℝ) hq2 m t hm
  linarith

end L323

open TNTool L322 in
theorem split322 (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    traceNorm (rho0 m q t - rho1 m q t) =
      traceNorm (PiEq m q t * (rho0 m q t - rho1 m q t) * PiEq m q t) +
        traceNorm (PiLt m q t * (rho0 m q t - rho1 m q t) * PiLt m q t) := by
  have hD : (rho0 m q t - rho1 m q t).IsHermitian := (rho0_herm m q t).sub (rho1_herm m q t)
  have hEq : PiEq m q t = Matrix.diagonal
      (fun X : Fin t → (Fin m → ZMod q) => if (colMat X).rank = t then (1 : ℂ) else 0) := rfl
  have hLt : PiLt m q t = Matrix.diagonal
      (fun X : Fin t → (Fin m → ZMod q) => if ¬ (colMat X).rank = t then (1 : ℂ) else 0) := by
    unfold PiLt
    rw [hEq, ← Matrix.diagonal_one, Matrix.diagonal_sub]
    congr 1
    funext X
    by_cases h : (colMat X).rank = t <;> simp [h]
  rw [hEq, hLt, traceNorm_compress _ hD, traceNorm_compress _ hD]
  exact traceNorm_two_block _ hD (fun X => (colMat X).rank = t)
    (fun X Y hX hY => blk m q t hm X Y hX hY)

open TNTool L322 L323 in
theorem prop324 (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    traceNorm (rho0 m q t - rho1 m q t) ≤ ((q : ℝ) + 2) * (q : ℝ) ^ ((t : ℤ) - m) := by
  rw [split322 m q t hm]
  have h1 := part1 m q t hm
  have h2 := part2 m q t hm
  linarith

namespace L325

open TNTool L322 L323

/-- The variational bound `tr(MD) ≤ ‖D‖₁/2` for `0 ≤ M ≤ 1` and traceless Hermitian `D`. -/
lemma trace_mul_le_half {κ : Type*} [Fintype κ] [DecidableEq κ] (M D : Matrix κ κ ℂ)
    (hM : M.PosSemidef) (hM1 : (1 - M).PosSemidef) (hD : D.IsHermitian) (htr : D.trace = 0) :
    (Matrix.trace (M * D)).re ≤ traceNorm D / 2 := by
  set U : Matrix κ κ ℂ := (hD.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  have hUU' : star U * U = 1 := Unitary.star_mul_self_of_mem (hD.eigenvectorUnitary).2
  have hDdiag : D = U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) * star U := by
    have := hD.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  set N := star U * M * U with hN
  have hNpsd : N.PosSemidef := by
    have := hM.conjTranspose_mul_mul_same U
    show (star U * M * U).PosSemidef
    rw [Matrix.star_eq_conjTranspose]
    exact this
  have hN1 : (1 - N).PosSemidef := by
    have := hM1.conjTranspose_mul_mul_same U
    rw [← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU'] at this
    show (1 - star U * M * U).PosSemidef
    exact this
  have htrMD : (M * D).trace = ∑ i, N i i * (hD.eigenvalues i : ℂ) := by
    conv_lhs => rw [hDdiag]
    have : M * (U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues) * star U) =
        (M * U * Matrix.diagonal (RCLike.ofReal ∘ hD.eigenvalues)) * star U := by
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    unfold Matrix.trace
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Matrix.diag_apply, Matrix.mul_diagonal]
    rfl
  have hμ0 : ∀ i, 0 ≤ (N i i).re ∧ (N i i).im = 0 := by
    intro i
    have := hNpsd.diag_nonneg (i := i)
    exact ⟨(Complex.nonneg_iff.mp this).1, ((Complex.nonneg_iff.mp this).2).symm⟩
  have hμ1 : ∀ i, (N i i).re ≤ 1 := by
    intro i
    have := hN1.diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.one_apply_eq] at this
    have h := (Complex.nonneg_iff.mp this).1
    simp at h
    linarith
  have hsumL : ∑ i, hD.eigenvalues i = 0 := by
    have := hD.trace_eq_sum_eigenvalues
    rw [htr] at this
    have h2 := congrArg Complex.re this
    simpa using h2.symm
  rw [htrMD, Complex.re_sum, traceNorm_eq_sum_abs D hD]
  have key : ∀ i, (N i i * (hD.eigenvalues i : ℂ)).re ≤ (|hD.eigenvalues i| + hD.eigenvalues i) / 2 := by
    intro i
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    obtain ⟨h0, _⟩ := hμ0 i
    have h1 := hμ1 i
    rcases le_or_gt 0 (hD.eigenvalues i) with hl | hl
    · rw [abs_of_nonneg hl]
      nlinarith
    · rw [abs_of_neg hl]
      nlinarith
  calc ∑ i, (N i i * (hD.eigenvalues i : ℂ)).re ≤ ∑ i, (|hD.eigenvalues i| + hD.eigenvalues i) / 2 :=
        Finset.sum_le_sum (fun i _ => key i)
    _ = (∑ i, |hD.eigenvalues i|) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hsumL, add_zero]

lemma trace_mul_proj {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) (w : κ → ℂ) :
    Matrix.trace (M * proj w) = star w ⬝ᵥ (M *ᵥ w) := by
  unfold Matrix.trace proj
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

lemma norm_omegaPow (q : ℕ) (a : ZMod q) : ‖omegaPow q a‖ = 1 := by
  unfold omegaPow
  rw [Complex.norm_exp]
  have : (2 * ↑Real.pi * Complex.I * ((a.val : ℂ) / (q : ℂ))).re = 0 := by
    simp [Complex.mul_re, Complex.div_re]
  rw [this, Real.exp_zero]

open Classical in
lemma card_hyperplane (m q : ℕ) [Fact q.Prime] (v : Fin m → ZMod q) (hv : v ≠ 0) :
    (Finset.univ.filter fun x : Fin m → ZMod q => x ⬝ᵥ v = 0).card = q ^ (m - 1) := by
  have hrank : (colMat (![v] : Fin 1 → Fin m → ZMod q)).rank = 1 := by
    have e : (colMat (![v] : Fin 1 → Fin m → ZMod q)).col = ![v] := by
      funext j r
      rfl
    rw [Matrix.rank_eq_finrank_span_cols, e]
    have hr : Set.range (![v] : Fin 1 → Fin m → ZMod q) = {v} := by
      ext w
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        fin_cases j
        rfl
      · rintro rfl
        exact ⟨0, rfl⟩
    rw [hr, finrank_span_singleton hv]
  have := card_ker m q 1 ![v] hrank
  rw [← this]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h j
    fin_cases j
    show ![v] 0 ⬝ᵥ x = 0
    simp only [Matrix.cons_val_zero]
    rw [dotProduct_comm]
    exact h
  · intro h
    have := h 0
    have h2 : ![v] 0 ⬝ᵥ x = 0 := this
    simp only [Matrix.cons_val_zero] at h2
    rw [dotProduct_comm]
    exact h2

lemma hr_sq (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) :
    ((q : ℝ) ^ (-((m : ℝ) - 1) / 2)) ^ 2 = ((q : ℝ) ^ (m - 1))⁻¹ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
  have : -((m : ℝ) - 1) / 2 * ((2 : ℕ) : ℝ) = -(((m - 1 : ℕ) : ℝ)) := by
    push_cast [Nat.cast_sub hm]
    ring
  rw [this, Real.rpow_neg hq0.le, Real.rpow_natCast]

lemma hyper_unit (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) (v : Fin m → ZMod q) (hv : v ≠ 0)
    (f : (Fin m → ZMod q) → ZMod q) : IsUnitVec (hyperState v f) := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  unfold IsUnitVec hyperState
  set r : ℝ := (q : ℝ) ^ (-((m : ℝ) - 1) / 2) with hrdef
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq0.le _
  have e : ∀ x : Fin m → ZMod q,
      ‖(if x ⬝ᵥ v = 0 then ((r : ℝ) : ℂ) * omegaPow q (f x) else 0)‖ ^ 2 =
        if x ⬝ᵥ v = 0 then r ^ 2 else 0 := by
    intro x
    split_ifs
    · rw [norm_mul, norm_omegaPow, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    · simp
  simp only [e]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    card_hyperplane m q v hv, hrdef, hr_sq m q hm]
  push_cast
  have : (q : ℝ) ^ (m - 1) ≠ 0 := by positivity
  field_simp

lemma phase_norm (m q : ℕ) [Fact q.Prime] (c : (Fin m → ZMod q) → ZMod q) (x : Fin m → ZMod q) :
    ‖phaseState c x‖ = (Real.sqrt ((q : ℝ) ^ m))⁻¹ := by
  unfold phaseState
  rw [norm_mul, norm_omegaPow, mul_one]
  have : (Fintype.card (Fin m → ZMod q) : ℝ) = (q : ℝ) ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  rw [this]
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma hyper_far (m q : ℕ) [Fact q.Prime] (hm : 1 ≤ m) (v : Fin m → ZMod q) (hv : v ≠ 0)
    (f c : (Fin m → ZMod q) → ZMod q) :
    ‖braket (phaseState c) (hyperState v f)‖ ^ 2 ≤ 1 / (q : ℝ) := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
  set r : ℝ := (q : ℝ) ^ (-((m : ℝ) - 1) / 2) with hrdef
  have hr0 : 0 ≤ r := Real.rpow_nonneg hq0.le _
  set sq : ℝ := (Real.sqrt ((q : ℝ) ^ m))⁻¹ with hsq
  have hsq0 : 0 ≤ sq := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hb : ‖braket (phaseState c) (hyperState v f)‖ ≤ (q : ℝ) ^ (m - 1) * (sq * r) := by
    unfold braket
    rw [dotProduct]
    refine (norm_sum_le _ _).trans ?_
    have e : ∀ x : Fin m → ZMod q, ‖star (phaseState c) x * hyperState v f x‖ ≤
        if x ⬝ᵥ v = 0 then sq * r else 0 := by
      intro x
      rw [Pi.star_apply, norm_mul, norm_star, phase_norm, ← hsq]
      unfold hyperState
      split_ifs
      · rw [norm_mul, norm_omegaPow, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hr0]
      · simp
    refine (Finset.sum_le_sum (fun x _ => e x)).trans (le_of_eq ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      card_hyperplane m q v hv]
    push_cast
    ring
  have hB0 : 0 ≤ (q : ℝ) ^ (m - 1) * (sq * r) := by positivity
  calc ‖braket (phaseState c) (hyperState v f)‖ ^ 2 ≤ ((q : ℝ) ^ (m - 1) * (sq * r)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = ((q : ℝ) ^ (m - 1)) ^ 2 * sq ^ 2 * r ^ 2 := by ring
    _ = 1 / (q : ℝ) := by
        rw [hrdef, hr_sq m q hm, hsq, inv_pow, Real.sq_sqrt (by positivity)]
        have hm' : (q : ℝ) ^ m = (q : ℝ) ^ (m - 1) * q := by
          rw [← pow_succ, Nat.sub_add_cancel hm]
        rw [hm']
        have : (q : ℝ) ^ (m - 1) ≠ 0 := by positivity
        field_simp

lemma tensorPow_trace {κ : Type*} [Fintype κ] (ψ : κ → ℂ) (hψ : IsUnitVec ψ) (k : ℕ) :
    Matrix.trace (proj (tensorPow ψ k)) = 1 := by
  unfold Matrix.trace proj tensorPow
  simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_prod]
  have e : ∀ a : Fin k → κ, (∏ j, ψ (a j)) * ∏ j, star (ψ (a j)) =
      ∏ j, ((‖ψ (a j)‖ ^ 2 : ℝ) : ℂ) := by
    intro a
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    have hs : star (ψ (a j)) = (starRingEnd ℂ) (ψ (a j)) := rfl
    rw [hs, Complex.mul_conj', Complex.ofReal_pow]
  simp only [e]
  have h2 := Finset.sum_pow' (Finset.univ : Finset κ) (fun x => ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) k
  rw [Fintype.piFinset_univ] at h2
  rw [← h2]
  unfold IsUnitVec at hψ
  rw [← Complex.ofReal_sum, hψ]
  simp

lemma mono_mem (m q : ℕ) (α : Fin m → Fin q) (hα : ((∑ i, (α i : ℕ) : ℕ) : ℤ) ≤ 2) :
    monomial α ∈ polySpace m q 2 :=
  Submodule.subset_span ⟨⟨α, hα⟩, rfl⟩

lemma coord_mem (m q : ℕ) [Fact q.Prime] (i : Fin m) :
    (fun x : Fin m → ZMod q => x i) ∈ polySpace m q 2 := by
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  let α : Fin m → Fin q := fun k => if k = i then ⟨1, hq⟩ else ⟨0, by omega⟩
  have h : monomial α = fun x => x i := by
    funext x
    simp only [monomial, α]
    rw [Finset.prod_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  rw [← h]
  apply mono_mem
  have : ∑ k, ((α k : Fin q) : ℕ) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [α]
    · intro k _ hk
      simp [α, hk]
    · simp
  rw [this]
  norm_num

lemma prod_mem (m q : ℕ) [Fact q.Prime] (i j : Fin m) :
    (fun x : Fin m → ZMod q => x i * x j) ∈ polySpace m q 2 := by
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  by_cases hij : i = j
  · subst hij
    by_cases hq2 : q = 2
    · subst hq2
      have h : (fun x : Fin m → ZMod 2 => x i * x i) = fun x => x i := by
        funext x
        rw [← sq]
        exact ZMod.pow_card (x i)
      rw [h]
      exact coord_mem m 2 i
    · have hq3 : 2 < q := by
        have := (Fact.out : q.Prime).two_le
        omega
      let α : Fin m → Fin q := fun k => if k = i then ⟨2, hq3⟩ else ⟨0, by omega⟩
      have h : monomial α = fun x => x i * x i := by
        funext x
        simp only [monomial, α]
        rw [Finset.prod_eq_single i]
        · simp [sq]
        · intro k _ hk
          simp [hk]
        · simp
      rw [← h]
      apply mono_mem
      have : ∑ k, ((α k : Fin q) : ℕ) = 2 := by
        rw [Finset.sum_eq_single i]
        · simp [α]
        · intro k _ hk
          simp [α, hk]
        · simp
      rw [this]
      norm_num
  · let α : Fin m → Fin q := fun k => if k = i ∨ k = j then ⟨1, hq⟩ else ⟨0, by omega⟩
    have h : monomial α = fun x => x i * x j := by
      funext x
      simp only [monomial, α]
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Finset.prod_eq_single i]
      · simp [hij]
      · intro k hk hki
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        simp [hki, hkj]
      · intro h
        exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) h
    rw [← h]
    apply mono_mem
    have : ∑ k, ((α k : Fin q) : ℕ) = 2 := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), Finset.sum_eq_single i]
      · simp [α, hij]
      · intro k hk hki
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        simp [α, hki, hkj]
      · intro h
        exact absurd (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) h
    rw [this]
    norm_num

lemma quad_mem (m q : ℕ) [Fact q.Prime] (Q : Matrix (Fin m) (Fin m) (ZMod q))
    (ℓ : Fin m → ZMod q) : quadPoly Q ℓ ∈ RM q m 2 := by
  have h : quadPoly Q ℓ = (∑ i, ∑ j, Q i j • (fun x : Fin m → ZMod q => x i * x j)) +
      ∑ i, ℓ i • (fun x : Fin m → ZMod q => x i) := by
    funext x
    simp only [quadPoly, dotProduct, Matrix.mulVec, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  rw [h]
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (prod_mem m q i j)
  · apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (coord_mem m q i)

lemma trace_rho0 (m q t : ℕ) [Fact q.Prime] : (rho0 m q t).trace = 1 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, rho0_diag]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← pow_mul]
  have : (q : ℂ) ^ (m * t) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : q.Prime).ne_zero)
  field_simp

lemma card_nonzero (m q : ℕ) [Fact q.Prime] :
    ((Finset.univ.filter fun v : Fin m → ZMod q => v ≠ 0).card : ℂ) = (q : ℂ) ^ m - 1 := by
  have : (Finset.univ.filter fun v : Fin m → ZMod q => v ≠ 0) = Finset.univ.erase 0 := by
    ext v; simp
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Nat.cast_sub, Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
  · push_cast; rfl
  · rw [Finset.card_univ]
    exact Fintype.card_pos

lemma card_matrix (m q : ℕ) [Fact q.Prime] :
    Fintype.card (Matrix (Fin m) (Fin m) (ZMod q)) = q ^ (m * m) := by
  rw [show Fintype.card (Matrix (Fin m) (Fin m) (ZMod q)) = Fintype.card (Fin m → Fin m → ZMod q)
    from rfl, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]

lemma trace_rho1 (m q t : ℕ) [Fact q.Prime] (hm : 1 ≤ m) : (rho1 m q t).trace = 1 := by
  unfold rho1
  rw [Matrix.trace_smul, Matrix.trace_sum]
  have e : ∀ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
      Matrix.trace (∑ Q : Matrix (Fin m) (Fin m) (ZMod q), ∑ ℓ : Fin m → ZMod q,
        proj (tensorPow (hyperState v (quadPoly Q ℓ)) t)) = (q : ℂ) ^ (m * m + m) := by
    intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_sum, tensorPow_trace _ (hyper_unit m q hm v hv0 _)]
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, card_matrix,
      Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul, card_nonzero, smul_eq_mul]
  have hq1 : (q : ℂ) ^ m - 1 ≠ 0 := by
    intro h
    have h' : ((q : ℝ) ^ m - 1 : ℝ) = 0 := by exact_mod_cast h
    have : (1 : ℝ) < (q : ℝ) ^ m :=
      one_lt_pow₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt) (by omega)
    linarith
  have hq2 : (q : ℂ) ^ (m * m + m) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Fact.out : q.Prime).ne_zero)
  field_simp

lemma accept0 (q : ℕ) [Fact q.Prime] (m k : ℕ) (ε : ℝ)
    (M : Matrix (Fin k → (Fin m → ZMod q)) (Fin k → (Fin m → ZMod q)) ℂ)
    (hM : IsTester (PC (RM q m 2)) ε k M) : 2 / 3 ≤ (Matrix.trace (M * rho0 m q k)).re := by
  obtain ⟨-, -, hacc, -⟩ := hM
  unfold rho0
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
  have hc : ((q : ℂ) ^ (m * m + m))⁻¹ = ((((q : ℝ) ^ (m * m + m))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
  have e : ∀ Q : Matrix (Fin m) (Fin m) (ZMod q),
      (Matrix.trace (M * ∑ ℓ : Fin m → ZMod q, proj (tensorPow (phaseState (quadPoly Q ℓ)) k))).re
        ≥ ∑ ℓ : Fin m → ZMod q, (2 / 3 : ℝ) := by
    intro Q
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_le_sum
    intro ℓ _
    rw [trace_mul_proj]
    exact hacc _ ⟨quadPoly Q ℓ, quad_mem m q Q ℓ, rfl⟩
  have hsum := Finset.sum_le_sum (fun Q (_ : Q ∈ (Finset.univ : Finset (Matrix (Fin m) (Fin m) (ZMod q)))) => e Q)
  simp only [Finset.sum_const, Finset.card_univ, card_matrix, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hqpos : (0 : ℝ) < (q : ℝ) ^ (m * m + m) := by
    have : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
    positivity
  calc (2 / 3 : ℝ) = ((q : ℝ) ^ (m * m + m))⁻¹ * (((q ^ (m * m) : ℕ) : ℝ) * (((q ^ m : ℕ) : ℝ) * (2 / 3))) := by
        push_cast
        rw [pow_add]
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
        have h1 : (q : ℝ) ^ (m * m) ≠ 0 := pow_ne_zero _ hq0.ne'
        have h2 : (q : ℝ) ^ m ≠ 0 := pow_ne_zero _ hq0.ne'
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

lemma reject1 (q : ℕ) [Fact q.Prime] (m k : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε1 : ε ≤ 1 - 1 / (q : ℝ))
    (M : Matrix (Fin k → (Fin m → ZMod q)) (Fin k → (Fin m → ZMod q)) ℂ)
    (hM : IsTester (PC (RM q m 2)) ε k M) : (Matrix.trace (M * rho1 m q k)).re ≤ 1 / 3 := by
  obtain ⟨-, -, -, hrej⟩ := hM
  unfold rho1
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
  have hq1 : (1 : ℝ) < (q : ℝ) ^ m :=
    one_lt_pow₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt) (by omega)
  have hc : (((q : ℂ) ^ m - 1) * (q : ℂ) ^ (m * m + m))⁻¹ =
      (((((q : ℝ) ^ m - 1) * (q : ℝ) ^ (m * m + m))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
  have e : ∀ v ∈ Finset.univ.filter (fun v : Fin m → ZMod q => v ≠ 0),
      (Matrix.trace (M * ∑ Q : Matrix (Fin m) (Fin m) (ZMod q), ∑ ℓ : Fin m → ZMod q,
        proj (tensorPow (hyperState v (quadPoly Q ℓ)) k))).re ≤
        ∑ Q : Matrix (Fin m) (Fin m) (ZMod q), ∑ ℓ : Fin m → ZMod q, (1 / 3 : ℝ) := by
    intro v hv
    have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_le_sum
    intro Q _
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    apply Finset.sum_le_sum
    intro ℓ _
    rw [trace_mul_proj]
    apply hrej _ (hyper_unit m q hm v hv0 _)
    rintro φ ⟨c, -, rfl⟩
    have := hyper_far m q hm v hv0 (quadPoly Q ℓ) c
    linarith
  have hsum := Finset.sum_le_sum e
  simp only [Finset.sum_const, Finset.card_univ, card_matrix, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hcardR : ((Finset.univ.filter fun v : Fin m → ZMod q => v ≠ 0).card : ℝ) = (q : ℝ) ^ m - 1 := by
    have h := card_nonzero m q
    have : (((Finset.univ.filter fun v : Fin m → ZMod q => v ≠ 0).card : ℝ) : ℂ) =
        (((q : ℝ) ^ m - 1 : ℝ) : ℂ) := by push_cast; exact h
    exact_mod_cast this
  rw [hcardR] at hsum
  have hqpos : (0 : ℝ) < (q : ℝ) ^ (m * m + m) := by
    have : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
    positivity
  calc _ ≤ (((q : ℝ) ^ m - 1) * (q : ℝ) ^ (m * m + m))⁻¹ * (((q : ℝ) ^ m - 1) *
        (((q ^ (m * m) : ℕ) : ℝ) * (((q ^ m : ℕ) : ℝ) * (1 / 3)))) :=
        mul_le_mul_of_nonneg_left hsum (by
          apply inv_nonneg.mpr; apply mul_nonneg (by linarith) hqpos.le)
    _ = 1 / 3 := by
        push_cast
        rw [pow_add]
        have : (q : ℝ) ^ m - 1 ≠ 0 := by linarith
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).pos
        have h1 : (q : ℝ) ^ (m * m) ≠ 0 := pow_ne_zero _ hq0.ne'
        have h2 : (q : ℝ) ^ m ≠ 0 := pow_ne_zero _ hq0.ne'
        field_simp

end L325

open TNTool L322 L323 L325 in
theorem solution (q : ℕ) [Fact q.Prime] (m : ℕ) (ε : ℝ) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 - 1 / (q : ℝ)) :
    ∀ (k : ℕ) (M : Matrix (Fin k → (Fin m → ZMod q)) (Fin k → (Fin m → ZMod q)) ℂ),
      IsTester (PC (RM q m 2)) ε k M → (m : ℤ) - 2 ≤ k := by
  intro k M hM
  by_contra hcon
  push Not at hcon
  have hkm : k + 3 ≤ m := by omega
  have hm : 1 ≤ m := by omega
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hqpos : (0 : ℝ) < q := by linarith
  have hD : (rho0 m q k - rho1 m q k).IsHermitian := (rho0_herm m q k).sub (rho1_herm m q k)
  have htrD : (rho0 m q k - rho1 m q k).trace = 0 := by
    rw [Matrix.trace_sub, trace_rho0, trace_rho1 m q k hm, sub_self]
  have hvar := trace_mul_le_half M (rho0 m q k - rho1 m q k) hM.1 hM.2.1 hD htrD
  have hp := prop324 m q k hm
  have h0 := accept0 q m k ε M hM
  have h1 := reject1 q m k hm ε hε1 M hM
  have hsplit : (Matrix.trace (M * (rho0 m q k - rho1 m q k))).re =
      (Matrix.trace (M * rho0 m q k)).re - (Matrix.trace (M * rho1 m q k)).re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have hz : (q : ℝ) ^ ((k : ℤ) - m) ≤ (q : ℝ) ^ ((-3 : ℤ)) :=
    zpow_le_zpow_right₀ (by linarith) (by omega)
  have hz3 : (q : ℝ) ^ ((-3 : ℤ)) = 1 / (q : ℝ) ^ 3 := by
    rw [_root_.zpow_neg, zpow_ofNat, one_div]
  have hfin : ((q : ℝ) + 2) * (q : ℝ) ^ ((-3 : ℤ)) ≤ 1 / 2 := by
    rw [hz3, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ (q:ℝ) - 2)
      (by positivity : (0:ℝ) ≤ (q:ℝ) ^ 2 + 2 * (q:ℝ) + 2)]
  have hmul := mul_le_mul_of_nonneg_left hz (by linarith : (0 : ℝ) ≤ (q : ℝ) + 2)
  have hvar2 := hvar
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hvar2
  have hA : (1 : ℝ) / 3 ≤ traceNorm (rho0 m q k - rho1 m q k) / 2 := by linarith
  have hB : traceNorm (rho0 m q k - rho1 m q k) ≤ 1 / 2 := by linarith
  linarith
