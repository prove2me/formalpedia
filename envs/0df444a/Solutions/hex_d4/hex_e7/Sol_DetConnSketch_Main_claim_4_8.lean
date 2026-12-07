-- Prove2me | solution 1 for DetConnSketch.Main.claim_4_8
-- status  : ACCEPTED   (disprove)
-- author  : @axhoover
-- created : 2026-12-06T15:44:05.73899+00:00
-- url     : https://prove2.me/submissions/7798ccc1-3340-4ac1-90c0-31abca28dfb8

import Mathlib
import Definitions.hex_0a.hex_13.Def_DetConnSketch_Main_SketchMatrices

set_option autoImplicit false

namespace DC48dis
open DetConnSketch.Main

/-- The ±1 matrix attached to a Boolean pattern. -/
def pm (b : Fin 13 → Fin 13 → Bool) : Matrix (Fin 13) (Fin 13) ℤ :=
  Matrix.of fun i j => if b i j then 1 else -1

lemma pm_inj : Function.Injective pm := by
  intro b c h
  funext i j
  have := congrFun (congrFun h i) j
  simp only [pm, Matrix.of_apply] at this
  cases hb : b i j <;> cases hc : c i j <;> simp_all

lemma cast_pm (b : Fin 13 → Fin 13 → Bool) :
    (pm b).map (Int.cast : ℤ → ZMod 2) = Matrix.vecMulVec (fun _ => 1) (fun _ => 1) := by
  ext i j
  simp only [pm, Matrix.map_apply, Matrix.of_apply, Matrix.vecMulVec_apply, mul_one]
  split_ifs <;> decide

lemma rank_ones :
    (Matrix.vecMulVec (fun _ : Fin 13 => (1 : ZMod 2)) (fun _ : Fin 13 => (1 : ZMod 2))).rank
      = 1 := by
  set A := Matrix.vecMulVec (fun _ : Fin 13 => (1 : ZMod 2)) (fun _ : Fin 13 => (1 : ZMod 2))
  refine le_antisymm (Matrix.rank_vecMulVec_le _ _) ?_
  by_contra h
  have h0 : A.rank = 0 := by omega
  unfold Matrix.rank at h0
  rw [Submodule.finrank_eq_zero] at h0
  have hv : A.mulVecLin (Pi.single 0 1) ∈ LinearMap.range A.mulVecLin := ⟨_, rfl⟩
  rw [h0, Submodule.mem_bot] at hv
  have := congrFun hv 0
  simp [A, Matrix.vecMulVec_apply] at this

lemma card_ge : 2 ^ 169 ≤ Nat.card {N : Matrix (Fin 13) (Fin 13) ℤ //
        (∀ i j, N i j = -1 ∨ N i j = 0 ∨ N i j = 1) ∧
        (∀ i, rowNnz N i ≤ 13) ∧ (∀ j, colNnz N j ≤ 13) ∧ nnz N ≤ 169 ∧
        (N.map (Int.cast : ℤ → ZMod 2)).rank = 1} := by
  let f : (Fin 13 → Fin 13 → Bool) → {N : Matrix (Fin 13) (Fin 13) ℤ //
        (∀ i j, N i j = -1 ∨ N i j = 0 ∨ N i j = 1) ∧
        (∀ i, rowNnz N i ≤ 13) ∧ (∀ j, colNnz N j ≤ 13) ∧ nnz N ≤ 169 ∧
        (N.map (Int.cast : ℤ → ZMod 2)).rank = 1} := fun b =>
    ⟨pm b, by
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_, ?_, ?_⟩
      · simp only [pm, Matrix.of_apply]; split_ifs <;> simp
      · unfold rowNnz
        exact le_trans (Finset.card_le_univ _) (by simp)
      · unfold colNnz
        exact le_trans (Finset.card_le_univ _) (by simp)
      · unfold nnz
        exact le_trans (Finset.card_le_univ _) (by simp)
      · rw [cast_pm]; exact rank_ones⟩
  have hf : Function.Injective f := by
    intro b c h
    exact pm_inj (congrArg Subtype.val h)
  have : Finite {N : Matrix (Fin 13) (Fin 13) ℤ //
        (∀ i j, N i j = -1 ∨ N i j = 0 ∨ N i j = 1) ∧
        (∀ i, rowNnz N i ≤ 13) ∧ (∀ j, colNnz N j ≤ 13) ∧ nnz N ≤ 169 ∧
        (N.map (Int.cast : ℤ → ZMod 2)).rank = 1} := by
    refine Finite.of_injective (fun N => fun i j => ((N.1 i j + 1).toNat : ZMod 3)) ?_
    intro N M h
    apply Subtype.ext
    funext i j
    have hij := congrFun (congrFun h i) j
    simp only at hij
    rcases N.2.1 i j with h1 | h1 | h1 <;> rcases M.2.1 i j with h2 | h2 | h2 <;>
      (simp only [h1, h2] at hij ⊢ <;> revert hij <;> decide)
  have := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using this

end DC48dis

open DetConnSketch.Main in
/-- Disproof of Claim 4.8 as formalized: over `ZMod 2`, all `2^169` matrices in `{±1}^{13×13}`
have rank 1, exceeding `(3·13)^{2·1·(13+2)} = 39^30`. -/
theorem solution : ¬ (∀ (F : Type) [Field F] [Fintype F]
    (n s t k R : ℕ) (_hn : 1 ≤ n) (_hs : s ≤ n),
    (Nat.card {N : Matrix (Fin s) (Fin s) ℤ //
        (∀ i j, N i j = -1 ∨ N i j = 0 ∨ N i j = 1) ∧
        (∀ i, rowNnz N i ≤ t) ∧ (∀ j, colNnz N j ≤ t) ∧ nnz N ≤ k ∧
        (N.map (Int.cast : ℤ → F)).rank = R} : ℝ) ≤
      min ((3 * (n : ℝ)) ^ (2 * R * (t + 2))) ((3 * (n : ℝ)) ^ (2 * k + 2))) := by
  intro h
  have h1 := h (ZMod 2) 13 13 13 169 1 (by norm_num) le_rfl
  have h2 : ((2 : ℝ) ^ 169) ≤ (Nat.card {N : Matrix (Fin 13) (Fin 13) ℤ //
        (∀ i j, N i j = -1 ∨ N i j = 0 ∨ N i j = 1) ∧
        (∀ i, rowNnz N i ≤ 13) ∧ (∀ j, colNnz N j ≤ 13) ∧ nnz N ≤ 169 ∧
        (N.map (Int.cast : ℤ → ZMod 2)).rank = 1} : ℝ) := by
    exact_mod_cast DC48dis.card_ge
  have h3 := le_trans h2 (le_trans h1 (min_le_left _ _))
  norm_num at h3
