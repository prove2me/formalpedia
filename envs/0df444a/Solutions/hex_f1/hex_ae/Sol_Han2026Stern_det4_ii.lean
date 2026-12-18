-- Prove2me | solution 1 for Han2026Stern.det4_ii
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:04:22.70031+00:00
-- url     : https://prove2.me/submissions/d56a35c4-25b2-4e9b-b5a6-ea320c8e1afe

import Theorems.hex_2d.hex_23.Thm_Han2026Stern_det4_i

open Han2026Stern Matrix Finset

private theorem diag_cofactor {m : ℕ} (A : Matrix (Fin m) (Fin m) (ZMod 2))
    (hs : A.transpose = A) (hr : A.rank = m - 1) (w : Fin m → ZMod 2) (hw : w ≠ 0)
    (hk : A.mulVec w = 0) (i : Fin m) : A.adjugate i i = w i := by
  rw [Matrix.adjugate_apply]
  by_cases hi : w i = 0
  · rw [hi, ← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨w, hw, by simp [Matrix.updateRow_mulVec, hk, hi]⟩
  have hdim : Module.finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = 1 := by
    have hh := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at hh
    rw [Matrix.rank] at hr
    have := i.isLt
    omega
  have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hdim
    (show w ∈ LinearMap.ker A.mulVecLin from hk) hw
  have hdet : (A.updateRow i (Pi.single i 1)).det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, hvk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    rw [Matrix.updateRow_mulVec, single_dotProduct, one_mul] at hvk
    have hvi : v i = 0 := by simpa using congrFun hvk i
    have hx (j : Fin m) (hj : j ≠ i) : (A *ᵥ v) j = 0 := by
      simpa [hj] using congrFun hvk j
    have hz : w ⬝ᵥ (A *ᵥ v) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← hs, Matrix.vecMul_transpose, hk, zero_dotProduct]
    rw [dotProduct, sum_eq_single i (fun j _ hj => by rw [hx j hj, mul_zero])
      (by simp)] at hz
    have hkv : v ∈ LinearMap.ker A.mulVecLin := by
      change A *ᵥ v = 0
      funext j
      rcases eq_or_ne j i with rfl | hj
      · exact (mul_eq_zero.mp hz).resolve_left hi
      exact hx j hj
    rw [hspan, Submodule.mem_span_singleton] at hkv
    obtain ⟨c, rfl⟩ := hkv
    rw [Pi.smul_apply, smul_eq_mul] at hvi
    exact hv (by rw [(mul_eq_zero.mp hvi).resolve_right hi, zero_smul])
  exact (show ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b by decide) _ _ hdet hi

private theorem sym_sum {m : ℕ} (f : Fin m → Fin m → ℤ) (hs : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) ≡ ∑ i, f i i [ZMOD 2] := by
  let g := fun i j => if i < j then f i j else 0
  have hh (i j : Fin m) : f i j = (g i j + g j i) + if i = j then f i i else 0 := by
    rcases lt_trichotomy i j with h | h | h
    · simp [g, h, h.ne, h.not_gt]
    · simp [h, g]
    · simp [g, h, h.ne', h.not_gt, hs i j]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [hh i j]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [sum_comm (f := fun i j => g j i)]
  rw [Int.ModEq]
  omega

theorem solution {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) (hA : A.transpose = A)
    (hB : B.transpose = B) (h4 : A.det ≡ 0 [ZMOD 4])
    (hrank : (A.map (Int.cast : ℤ → ZMod 2)).rank = m - 1) (w : Fin m → ZMod 2) (hw : w ≠ 0)
    (hker : (A.map (Int.cast : ℤ → ZMod 2)).mulVec w = 0) :
    (A + 2 • B).det ≡ 2 * ∑ i, ((w i).val : ℤ) * B i i [ZMOD 4] := by
  have hs : A.adjugate.transpose = A.adjugate := by rw [Matrix.adjugate_transpose, hA]
  have ho : (A.adjugate * B).trace ≡ ∑ i, A.adjugate i i * B i i [ZMOD 2] := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply sym_sum (fun i j => A.adjugate i j * B j i)
    intro i j
    rw [← Matrix.transpose_apply A.adjugate j i, hs, ← Matrix.transpose_apply B i j, hB]
  have hc : (∑ i, A.adjugate i i * B i i) ≡ ∑ i, ((w i).val : ℤ) * B i i [ZMOD 2] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mp
    push_cast
    apply sum_congr rfl
    intro i _
    have hadj := (Int.castRingHom (ZMod 2)).map_adjugate A
    have hm : (A.map (Int.cast : ℤ → ZMod 2)).transpose = A.map Int.cast := by
      rw [← Matrix.transpose_map, hA]
    have hd := diag_cofactor _ hm hrank w hw hker i
    change ((Int.castRingHom (ZMod 2)).mapMatrix A).adjugate i i = w i at hd
    rw [← hadj] at hd
    change (A.adjugate i i : ZMod 2) = w i at hd
    simp [hd]
  apply (det4_i A B).trans
  have he := ho.trans hc
  rw [Int.ModEq] at h4 he ⊢
  omega
