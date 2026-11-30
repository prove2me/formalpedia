-- Prove2me | solution 1 for CommutativeRankNC.Approximation.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:16.935707+00:00
-- url     : https://prove2.me/submissions/825d6891-b071-4882-83e3-41fd4dcdeb51

import Theorems.hex_a2.hex_bc.Thm_CommutativeRankNC_Approximation_theorem_2_4
import Theorems.hex_45.hex_9c.Thm_CommutativeRankNC_Approximation_lemma_3_3
import Theorems.hex_49.hex_a8.Thm_CommutativeRankNC_Approximation_Aux_MOM_scaling_of_fullRank
import Definitions.hex_93.hex_03.Def_CommutativeRankNC_Approximation_MatrixSpace
namespace CommutativeRankNC.Approximation
open Matrix
theorem t35_minor {F : Type*} [Field F] {p q : ℕ} (M : Matrix (Fin p) (Fin q) F) :
    ∃ f : Fin M.rank → Fin p, ∃ g : Fin M.rank → Fin q, (M.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' F M.row
  haveI : Finite κ := Finite.of_injective a ha
  haveI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = M.rank := by
    rw [M.rank_eq_finrank_span_row, ← hsp]
    exact (finrank_span_eq_card hli).symm
  set N1 : Matrix κ (Fin q) F := M.submatrix a id with hN1
  have hN1r : N1.rank = Fintype.card κ := LinearIndependent.rank_matrix hli
  obtain ⟨κ', b, hb, hsp', hli'⟩ := exists_linearIndependent' F N1ᵀ.row
  haveI : Finite κ' := Finite.of_injective b hb
  haveI : Fintype κ' := Fintype.ofFinite κ'
  have hcard' : Fintype.card κ' = Fintype.card κ := by
    rw [← hN1r, ← rank_transpose, N1ᵀ.rank_eq_finrank_span_row, ← hsp']
    exact (finrank_span_eq_card hli').symm
  let e : κ' ≃ κ := Fintype.equivOfCardEq hcard'
  let N3 : Matrix κ κ F := (N1ᵀ.submatrix b id).submatrix e.symm id
  have hli3 : LinearIndependent F N3.row := hli'.comp e.symm e.symm.injective
  have hU : IsUnit N3 := linearIndependent_rows_iff_isUnit.mp hli3
  have hdet3 : N3.det ≠ 0 := (isUnit_iff_isUnit_det N3).mp hU |>.ne_zero
  let σ : Fin M.rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, b ∘ e.symm ∘ σ, ?_⟩
  have h1 : M.submatrix (a ∘ σ) (b ∘ e.symm ∘ σ) = N3ᵀ.submatrix σ σ := by
    ext i j; rfl
  rw [h1, det_submatrix_equiv_self, det_transpose]
  exact hdet3
end CommutativeRankNC.Approximation
namespace CommutativeRankNC.Approximation
open Matrix
theorem t35_rankC {r n : ℕ} (M : QMatrix n) (f g : Fin r → Fin n) :
    ((M.submatrix f g).map (Rat.castHom ℂ)).rank ≤ M.rank := by
  obtain ⟨f', g', h⟩ := t35_minor ((M.submatrix f g).map (Rat.castHom ℂ))
  have h2 : ((M.submatrix f g).map (Rat.castHom ℂ)).submatrix f' g' =
      (Rat.castHom ℂ).mapMatrix (M.submatrix (f ∘ f') (g ∘ g')) := rfl
  rw [h2, ← RingHom.map_det] at h
  have h3 : (M.submatrix (f ∘ f') (g ∘ g')).det ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  have h4 := rank_of_det_ne_zero h3
  rw [Fintype.card_fin] at h4
  rw [← h4]
  exact rank_submatrix_le _ _ _
theorem t35_point {n m : ℕ} (B : Fin m → QMatrix n) :
    ∃ f g : Fin (genericPencil B).rank → Fin n, ∃ a : Fin m → ℚ,
      ((pencilEval B a).submatrix f g).det ≠ 0 := by
  obtain ⟨f, g, h⟩ := t35_minor (genericPencil B)
  refine ⟨f, g, ?_⟩
  let PM : Matrix (Fin n) (Fin n) (MvPolynomial (Fin m) ℚ) :=
    fun u v => ∑ i, MvPolynomial.X i * MvPolynomial.C (B i u v)
  have h1 : (genericPencil B).submatrix f g =
      (algebraMap (MvPolynomial (Fin m) ℚ) (RationalFunctions m)).mapMatrix (PM.submatrix f g) := rfl
  rw [h1, ← RingHom.map_det] at h
  have h2 : (PM.submatrix f g).det ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  by_contra hno
  push Not at hno
  apply h2
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  have : MvPolynomial.eval a (PM.submatrix f g).det = ((pencilEval B a).submatrix f g).det := by
    rw [RingHom.map_det]
    congr 1
    ext u v
    simp [PM, pencilEval, Matrix.sum_apply, Matrix.submatrix_apply]
    change MvPolynomial.eval a (∑ i, MvPolynomial.X i * MvPolynomial.C (B i (f u) (g v))) = _
    simp
  rw [this]; exact hno a
theorem t35_core {n m : ℕ} (B : Fin m → QMatrix n) (p : SignVector m → ℝ) (hp : TWiseUnbiased 4 p)
    (hr : 0 < (genericPencil B).rank) :
    ∃ e, 0 < p e ∧ cZero * ((genericPencil B).rank : ℝ) ≤
      ((pencilEval B (fun i => signValue (e i))).rank : ℝ) := by
  obtain ⟨f, g, a, hdet⟩ := t35_point B
  let D : Fin m → CMatrix (genericPencil B).rank := fun i => ((B i).submatrix f g).map (Rat.castHom ℂ)
  have hDsum : ∀ x : Fin m → ℚ, ∑ i, ((x i : ℚ) : ℂ) • D i =
      ((pencilEval B x).submatrix f g).map (Rat.castHom ℂ) := by
    intro x; ext u v; simp [D, pencilEval, Matrix.sum_apply]
  have hD : HasFullRankSpan D := by
    refine ⟨fun i => (a i : ℂ), ?_⟩
    rw [hDsum, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    have := RingHom.map_det (Rat.castHom ℂ) ((pencilEval B a).submatrix f g)
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    exact (map_ne_zero _).mpr hdet
  have hrpos : (0:ℝ) < (genericPencil B).rank := by exact_mod_cast hr
  obtain ⟨L, R, hLR⟩ := Aux.MOM_scaling_of_fullRank D hD (1 / (16 * ((genericPencil B).rank : ℝ)))
    (by positivity)
  have hA : HasFullRankSpan (fun i => (L : CMatrix _) * D i * (R : CMatrix _)) := by
    obtain ⟨b, hb⟩ := hD
    refine ⟨b, ?_⟩
    have : ∑ i, b i • ((L : CMatrix _) * D i * (R : CMatrix _)) =
        (L : CMatrix _) * (∑ i, b i • D i) * (R : CMatrix _) := by
      simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [this]; exact (L.isUnit.mul hb).mul R.isUnit
  obtain ⟨-, e, hpe, hrk⟩ := lemma_3_3 hr _ hA hLR p hp
  refine ⟨e, hpe, ?_⟩
  have hsA : signedMatrix (fun i => (L : CMatrix _) * D i * (R : CMatrix _)) e =
      (L : CMatrix _) * signedMatrix D e * (R : CMatrix _) := by
    simp only [signedMatrix, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hL : IsUnit (L : CMatrix (genericPencil B).rank).det := by
    have := L.isUnit; rwa [Matrix.isUnit_iff_isUnit_det] at this
  have hR : IsUnit (R : CMatrix (genericPencil B).rank).det := by
    have := R.isUnit; rwa [Matrix.isUnit_iff_isUnit_det] at this
  have hsD : signedMatrix D e =
      ((pencilEval B (fun i => signValue (e i))).submatrix f g).map (Rat.castHom ℂ) := by
    rw [signedMatrix]; exact hDsum _
  rw [hsA, rank_mul_eq_left_of_isUnit_det _ _ hR, rank_mul_eq_right_of_isUnit_det _ _ hL, hsD] at hrk
  have := t35_rankC (pencilEval B (fun i => signValue (e i))) f g
  calc _ ≤ _ := hrk
    _ ≤ _ := by exact_mod_cast this
theorem t35_unif {m : ℕ} (hm : m ≤ 1) : TWiseUnbiased 4 (fun _ : SignVector m => (1/2:ℝ)^m) := by
  interval_cases m
  · refine ⟨⟨fun _ => by positivity, by simp⟩, ?_⟩
    intro s _ I δ
    have hs : s = 0 := by
      rcases Nat.eq_zero_or_pos s with h | h
      · exact h
      · exact (I ⟨0, h⟩).elim0
    subst hs; simp
  · refine ⟨⟨fun _ => by positivity, ?_⟩, ?_⟩
    · simp
    intro s _ I δ
    have hs : s ≤ 1 := by simpa using Fintype.card_le_of_embedding I
    interval_cases s
    · simp
    · rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
      have hI : I 0 = 0 := Subsingleton.elim _ _
      simp [Fin.forall_fin_one]
theorem t35_small {m n : ℕ} (hm : m ≤ 1) (B : Fin m → QMatrix n) (e e' : SignVector m) :
    (pencilEval B (fun i => signValue (e i))).rank = (pencilEval B (fun i => signValue (e' i))).rank := by
  interval_cases m
  · rw [Subsingleton.elim e e']
  · have hv : ∀ b : Bool, signValue b ≠ 0 := by intro b; cases b <;> simp [signValue]
    simp only [pencilEval, Fin.sum_univ_one]
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (hv _)),
      rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (hv _))]
theorem t35_main {n m : ℕ} (B : Fin m → QMatrix n) :
    ∃ e ∈ signSupport m 4, cZero * ((genericPencil B).rank : ℝ) ≤
      ((pencilEval B (fun i => signValue (e i))).rank : ℝ) := by
  have hmem0 : signSeed m 4 0 ∈ signSupport m 4 := by
    unfold signSupport signList
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨0, List.mem_range.mpr (by unfold seedCard fieldCard; positivity), rfl⟩
  rcases Nat.eq_zero_or_pos (genericPencil B).rank with h0 | hr
  · refine ⟨_, hmem0, ?_⟩
    rw [h0]; simp
  by_cases hm : 2 ≤ m
  · have hlt : ∀ i : Fin m, i.val < fieldCard m := fun i =>
      lt_of_lt_of_le i.2 (le_trans (le_max_right 2 m) (Nat.le_pow_clog (by norm_num) _))
    let α : Fin m ↪ Fin (fieldCard m) :=
      ⟨fun i => ⟨i.val, hlt i⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hp : TWiseUnbiased 4 (signWeight m 4) := theorem_2_4 m 4 hm (by norm_num) α
    obtain ⟨e, hpe, hrk⟩ := t35_core B _ hp hr
    refine ⟨e, ?_, hrk⟩
    unfold signWeight at hpe
    have hc : 0 < (List.range (seedCard m 4)).countP (fun a => decide (signSeed m 4 a = e)) := by
      by_contra h
      have h' : (List.range (seedCard m 4)).countP (fun a => decide (signSeed m 4 a = e)) = 0 := by
        omega
      rw [h'] at hpe; simp at hpe
    obtain ⟨a, ha, hae⟩ := List.countP_pos_iff.mp hc
    unfold signSupport signList
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨a, ha, of_decide_eq_true hae⟩
  · obtain ⟨e, -, hrk⟩ := t35_core B (fun _ => (1/2:ℝ)^m) (t35_unif (by omega)) hr
    refine ⟨_, hmem0, ?_⟩
    rwa [t35_small (by omega) B (signSeed m 4 0) e]
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution {n m : ℕ} (B : Fin m → QMatrix n) :
    ∃ e ∈ signSupport m 4,
      cZero * ((genericPencil B).rank : ℝ) ≤
        ((pencilEval B (fun i => signValue (e i))).rank : ℝ) := t35_main B
