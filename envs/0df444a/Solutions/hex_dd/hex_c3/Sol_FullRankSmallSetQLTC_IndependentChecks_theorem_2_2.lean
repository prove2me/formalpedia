-- Prove2me | solution 1 for FullRankSmallSetQLTC.IndependentChecks.theorem_2_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:06:57.374438+00:00
-- url     : https://prove2.me/submissions/6a12466a-a17c-4605-aa56-75b06d4c71a7

import Mathlib
import Definitions.hex_21.hex_47.Def_FullRankSmallSetQLTC_IndependentChecks_BalancedProduct
import Theorems.hex_58.hex_fd.Thm_FullRankSmallSetQLTC_IndependentChecks_lemma_2_1

section
set_option autoImplicit false

namespace FullRankSmallSetQLTC.IndependentChecks.Dev.L22

open Matrix

theorem blockDiagonal_mulVec_zero {R L ι : Type*} [Fintype R] [Fintype L] [Fintype ι] [DecidableEq ι]
    (M : Matrix R L (ZMod 2)) (hM : Function.Injective M.mulVec)
    (v : (L × ι) → ZMod 2) (hv : (blockDiagonal fun _ : ι => M) *ᵥ v = 0) : v = 0 := by
  funext ⟨l, k⟩
  have : M *ᵥ (fun j => v (j, k)) = 0 := by
    funext i
    have := congrFun hv (i, k)
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, Pi.zero_apply] at this ⊢
    rw [← this, Finset.sum_comm]
    simp
  have h0 : (fun j => v (j, k)) = 0 := hM (by rw [this]; simp)
  exact congrFun h0 l

theorem inj_of_block {R L R' L' ι : Type*} [Fintype R] [Fintype L] [Fintype R'] [Fintype L']
    [Fintype ι] [DecidableEq ι] (S : Matrix R' L' (ZMod 2)) (M : Matrix R L (ZMod 2))
    (hM : Function.Injective M.mulVec) (e₀ : L' ≃ L × ι) (e₁ : R' ≃ R × ι)
    (hS : S.submatrix e₁.symm e₀.symm = blockDiagonal fun _ => M) :
    Function.Injective S.mulVec := by
  have key : ∀ x, S *ᵥ x = 0 → x = 0 := by
    intro x hx
    have h1 : (S.submatrix e₁.symm e₀.symm) *ᵥ (x ∘ e₀.symm) = 0 := by
      rw [submatrix_mulVec_equiv]
      have : (x ∘ e₀.symm) ∘ e₀.symm.symm = x := by funext a; simp
      rw [this, hx]; rfl
    rw [hS] at h1
    have h2 := blockDiagonal_mulVec_zero M hM _ h1
    funext a
    have := congrFun h2 (e₀ a)
    simpa using this
  intro x y h
  exact sub_eq_zero.1 (key _ (by rw [mulVec_sub, h, sub_self]))

theorem inj_transpose_of_surj {R L : Type*} [Fintype R] [Fintype L] (M : Matrix R L (ZMod 2))
    (hM : Function.Surjective M.mulVec) : Function.Injective Mᵀ.mulVec := by
  have h1 : M.rank = Fintype.card R := by
    unfold Matrix.rank
    have : LinearMap.range M.mulVecLin = ⊤ := LinearMap.range_eq_top.2 hM
    rw [this, finrank_top]; simp
  have h2 : Mᵀ.rank = Fintype.card R := by rw [Matrix.rank_transpose, h1]
  unfold Matrix.rank at h2
  have h3 := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  rw [h2] at h3
  simp only [Module.finrank_fintype_fun_eq_card] at h3
  have h4 : Module.finrank (ZMod 2) (LinearMap.ker Mᵀ.mulVecLin) = 0 := by omega
  have h5 : LinearMap.ker Mᵀ.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h4
  exact LinearMap.ker_eq_bot.1 h5

theorem rank_of_inj {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n (ZMod 2))
    (h : Function.Injective Mᵀ.mulVec) : M.rank = Fintype.card m := by
  rw [← Matrix.rank_transpose]
  unfold Matrix.rank
  rw [LinearMap.finrank_range_of_inj (f := Mᵀ.mulVecLin) h]
  simp

end FullRankSmallSetQLTC.IndependentChecks.Dev.L22

namespace FullRankSmallSetQLTC.IndependentChecks

open MulAction Matrix
open Classical in
theorem chk_theorem_2_2 (G : Type*) [Group G] {A₀ A₁ B₀ B₁ : Type*}
    [MulAction G A₀] [MulAction G A₁] [MulAction G B₀] [MulAction G B₁]
    [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁]
    [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁]
    (adjA : A₀ → A₁ → Prop) [DecidableRel adjA] (adjB : B₀ → B₁ → Prop) [DecidableRel adjB]
    (hA₀ : IsFreeAction G A₀) (hA₁ : IsFreeAction G A₁)
    (hB₀ : IsFreeAction G B₀) (hB₁ : IsFreeAction G B₁)
    (hA : IsInvariantRel G adjA) (hB : IsInvariantRel G adjB)
    (hinj : Function.Injective (adjMatrix adjA).mulVec)
    (hsurj : Function.Surjective (adjMatrix adjB).mulVec) :
    (bpHX G adjA adjB).rank = Fintype.card (BPVert G A₀ B₀) ∧
    (bpHZ G adjA adjB).rank = Fintype.card (BPVert G A₁ B₁) := by
  obtain ⟨⟨e₀, e₁, hS₀⟩, -, -, ⟨f₀, f₁, hT₁⟩⟩ := lemma_2_1 G adjA adjB hA₀ hA₁ hB₀ hB₁ hA hB
  constructor
  · apply Dev.L22.rank_of_inj
    have hS : Function.Injective (Smap G adjA B₀).mulVec :=
      Dev.L22.inj_of_block _ _ hinj e₀ e₁ hS₀
    intro x y hxy
    apply hS
    have h := congrArg (fun z => z ∘ Sum.inl) hxy
    simpa [bpHX, Matrix.transpose_fromCols, Matrix.fromRows_mulVec] using h
  · apply Dev.L22.rank_of_inj
    have hT : Function.Injective (Tmap G adjB A₁)ᵀ.mulVec := by
      refine Dev.L22.inj_of_block _ _ (Dev.L22.inj_transpose_of_surj _ hsurj) f₁ f₀ ?_
      rw [← Matrix.transpose_submatrix, hT₁, Matrix.blockDiagonal_transpose]
    intro x y hxy
    apply hT
    have h := congrArg (fun z => z ∘ Sum.inl) hxy
    simpa [bpHZ, Matrix.transpose_fromCols, Matrix.fromRows_mulVec] using h

end FullRankSmallSetQLTC.IndependentChecks
end

theorem solution : type_of% @FullRankSmallSetQLTC.IndependentChecks.chk_theorem_2_2 := @FullRankSmallSetQLTC.IndependentChecks.chk_theorem_2_2
