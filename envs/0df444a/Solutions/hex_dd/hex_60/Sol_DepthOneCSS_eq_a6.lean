-- Prove2me | solution 1 for DepthOneCSS.eq_a6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:17:55.032921+00:00
-- url     : https://prove2.me/submissions/943053c6-7996-49b6-8d58-4afbd8d9b214

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

open Finset Matrix Complex

open DepthOneCSS

set_option linter.unusedSectionVars false

namespace EqA6Aux

section Gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

lemma mem_perp (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp Y ↔ ∀ y ∈ Y, y ⬝ᵥ v = 0 := Iff.rfl

lemma perp_perp (Y : Submodule (ZMod 2) (BVec ι)) : perp (perp Y) = Y := by
  unfold perp
  apply LinearMap.BilinForm.orthogonal_orthogonal
  · constructor
    · intro m hm
      funext i
      have := hm (Pi.single i 1)
      simpa [dotProduct, Pi.single_apply] using this
    · intro m hm
      funext i
      have := hm (Pi.single i 1)
      simpa [dotProduct, Pi.single_apply] using this
  · intro m n h
    simp only [dotProductBilin_apply_apply] at h ⊢
    rw [dotProduct_comm]; exact h

lemma dot_mulVec_left (C : Matrix ι ι (ZMod 2)) (x v : BVec ι) :
    (C *ᵥ x) ⬝ᵥ v = x ⬝ᵥ (Cᵀ *ᵥ v) := by
  rw [Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]

lemma mem_perp_map (C : Matrix ι ι (ZMod 2)) (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ perp (Y.map C.mulVecLin) ↔ Cᵀ *ᵥ v ∈ perp Y := by
  rw [mem_perp, mem_perp]
  constructor
  · intro h x hx
    have := h (C *ᵥ x) ⟨x, hx, rfl⟩
    rwa [dot_mulVec_left] at this
  · rintro h y ⟨x, hx, rfl⟩
    rw [Matrix.mulVecLin_apply, dot_mulVec_left]
    exact h x hx

lemma mem_map_iff (C D : Matrix ι ι (ZMod 2)) (hDC : D * C = 1) (hCD : C * D = 1)
    (Y : Submodule (ZMod 2) (BVec ι)) (v : BVec ι) :
    v ∈ Y.map C.mulVecLin ↔ D *ᵥ v ∈ Y := by
  simp only [Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [Matrix.mulVec_mulVec, hDC, Matrix.one_mulVec]
  · intro h
    exact ⟨D *ᵥ v, h, by rw [Matrix.mulVec_mulVec, hCD, Matrix.one_mulVec]⟩

/-- A matrix connecting only coordinates of the same part. -/
def PartLocal {β : Type*} (p : ι → β) (A : Matrix ι ι (ZMod 2)) : Prop :=
  ∀ c c', A c c' ≠ 0 → p c = p c'

lemma PartLocal.transpose {β : Type*} {p : ι → β} {A : Matrix ι ι (ZMod 2)}
    (hA : PartLocal p A) : PartLocal p Aᵀ := fun c c' h => (hA c' c h).symm

lemma image_supp_mulVec_subset {β : Type*} [DecidableEq β] (p : ι → β)
    (A : Matrix ι ι (ZMod 2)) (hA : PartLocal p A) (v : BVec ι) :
    (supp (A *ᵥ v)).image p ⊆ (supp v).image p := by
  intro b hb
  simp only [Finset.mem_image, supp, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
  obtain ⟨c, hc, rfl⟩ := hb
  have hex : ∃ c', A c c' * v c' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hc
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun c' _ => hcon c'
  obtain ⟨c', hc'⟩ := hex
  exact ⟨c', right_ne_zero_of_mul hc', (hA c c' (left_ne_zero_of_mul hc')).symm⟩

lemma image_supp_mulVec_eq {β : Type*} [DecidableEq β] (p : ι → β)
    (A B : Matrix ι ι (ZMod 2)) (hA : PartLocal p A) (hB : PartLocal p B) (hBA : B * A = 1)
    (v : BVec ι) : (supp (A *ᵥ v)).image p = (supp v).image p := by
  apply Finset.Subset.antisymm (image_supp_mulVec_subset p A hA v)
  have := image_supp_mulVec_subset p B hB (A *ᵥ v)
  rwa [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec] at this

lemma pauliSupp_eq_union (a b : BVec ι) : pauliSupp a b = supp a ∪ supp b := by
  ext i; simp [pauliSupp, supp]

lemma partsMet_pauliSupp {β : Type*} [DecidableEq β] (p : ι → β) (a b : BVec ι) :
    CSSCode.partsMet p (pauliSupp a b) = ((supp a).image p ∪ (supp b).image p).card := by
  rw [CSSCode.partsMet, pauliSupp_eq_union, Finset.image_union]

lemma add_self_mat {m n : Type*} (X : Matrix m n (ZMod 2)) : X + X = 0 := by
  ext i j
  simp [CharTwo.add_self_eq_zero]

end Gen

section Coupled

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

/-- The inverse of `E`: `E⁻¹ = [[I, M], [N, I + N M]]` (the CNOT circuits in reverse order). -/
def Einv (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    Matrix (σ ⊕ κ) (σ ⊕ κ) (ZMod 2) :=
  Matrix.fromBlocks 1 M N (1 + N * M)

lemma Einv_mul_E (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    Einv M N * matE M N = 1 := by
  unfold Einv matE
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · rw [Matrix.one_mul, add_assoc, add_self_mat, add_zero]
  · rw [Matrix.one_mul, Matrix.mul_one, add_self_mat]
  · rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
    have : N + N * (M * N) + (N + N * (M * N)) = 0 := add_self_mat _
    rw [← this]
  · rw [Matrix.mul_one, ← add_assoc, add_comm (N * M) 1, add_assoc, add_self_mat, add_zero]

lemma E_mul_Einv (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    matE M N * Einv M N = 1 :=
  mul_eq_one_comm.mp (Einv_mul_E M N)

lemma matEinvT_eq (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    matEinvT M N = (Einv M N)ᵀ := by
  unfold matEinvT Einv
  rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_mul]

lemma ET_mul_EinvT (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    (matE M N)ᵀ * matEinvT M N = 1 := by
  rw [matEinvT_eq, ← Matrix.transpose_mul, Einv_mul_E, Matrix.transpose_one]

lemma EinvT_mul_ET (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) :
    matEinvT M N * (matE M N)ᵀ = 1 :=
  mul_eq_one_comm.mp (ET_mul_EinvT M N)

lemma partitionF_inl (M : Matrix σ κ (ZMod 2)) (i : σ) :
    partitionF M (Sum.inl i) = Sum.inl i := rfl

lemma partitionF_inr (M : Matrix σ κ (ZMod 2)) (hdisj : SetsDisjoint M) (i : σ) (q : κ)
    (h : M i q = 1) : partitionF M (Sum.inr q) = Sum.inl i := by
  have hex : ∃ i, M i q = 1 := ⟨i, h⟩
  simp only [partitionF]
  rw [dif_pos hex]
  congr 1
  exact hdisj q _ _ hex.choose_spec h

lemma eq_one_of_ne_zero {z : ZMod 2} (h : z ≠ 0) : z = 1 := by
  rcases zmod2_cases z with h' | h'
  · exact absurd h' h
  · exact h'

lemma partLocal_matE (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2))
    (hdisj : SetsDisjoint M) (hN : N = 0 ∨ ∀ q i, N q i = 1 → M i q = 1) :
    PartLocal (partitionF M) (matE M N) := by
  intro c c' hc
  rcases c with i | q <;> rcases c' with i' | q'
  · simp only [matE, Matrix.fromBlocks_apply₁₁] at hc
    by_cases hii : i = i'
    · rw [hii]
    · exfalso
      apply hc
      rw [Matrix.add_apply, Matrix.one_apply_ne hii, zero_add, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun q _ => ?_
      rcases hN with hN0 | hNc
      · simp [hN0]
      · rcases zmod2_cases (M i q) with h1 | h1
        · simp [h1]
        · rcases zmod2_cases (N q i') with h2 | h2
          · simp [h2]
          · exact absurd (hdisj q i i' h1 (hNc q i' h2)) hii
  · simp only [matE, Matrix.fromBlocks_apply₁₂] at hc
    rw [partitionF_inl, partitionF_inr M hdisj i q' (eq_one_of_ne_zero hc)]
  · simp only [matE, Matrix.fromBlocks_apply₂₁] at hc
    rcases hN with hN0 | hNc
    · simp [hN0] at hc
    · rw [partitionF_inl, partitionF_inr M hdisj i' q (hNc q i' (eq_one_of_ne_zero hc))]
  · simp only [matE, Matrix.fromBlocks_apply₂₂] at hc
    by_cases hqq : q = q'
    · rw [hqq]
    · exact absurd (Matrix.one_apply_ne hqq) hc

lemma partLocal_Einv (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2))
    (hdisj : SetsDisjoint M) (hN : N = 0 ∨ ∀ q i, N q i = 1 → M i q = 1) :
    PartLocal (partitionF M) (Einv M N) := by
  intro c c' hc
  rcases c with i | q <;> rcases c' with i' | q'
  · simp only [Einv, Matrix.fromBlocks_apply₁₁] at hc
    by_cases hii : i = i'
    · rw [hii]
    · exact absurd (Matrix.one_apply_ne hii) hc
  · simp only [Einv, Matrix.fromBlocks_apply₁₂] at hc
    rw [partitionF_inl, partitionF_inr M hdisj i q' (eq_one_of_ne_zero hc)]
  · simp only [Einv, Matrix.fromBlocks_apply₂₁] at hc
    rcases hN with hN0 | hNc
    · simp [hN0] at hc
    · rw [partitionF_inl, partitionF_inr M hdisj i' q (hNc q i' (eq_one_of_ne_zero hc))]
  · simp only [Einv, Matrix.fromBlocks_apply₂₂] at hc
    by_cases hqq : q = q'
    · rw [hqq]
    · rw [Matrix.add_apply, Matrix.one_apply_ne hqq, zero_add, Matrix.mul_apply] at hc
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
      have h1 : N q i = 1 := eq_one_of_ne_zero (left_ne_zero_of_mul hi)
      have h2 : M i q' = 1 := eq_one_of_ne_zero (right_ne_zero_of_mul hi)
      rcases hN with hN0 | hNc
      · simp [hN0] at h1
      · rw [partitionF_inr M hdisj i q (hNc q i h1), partitionF_inr M hdisj i q' h2]

lemma nontrivial_iff (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (v w : BVec (σ ⊕ κ)) :
    (coupledCode S K M N).IsNontrivialLogical v w ↔
      (S.prod K).IsNontrivialLogical (Einv M N *ᵥ v) ((matE M N)ᵀ *ᵥ w) := by
  unfold CSSCode.IsNontrivialLogical
  have h1 : v ∈ perp (coupledCode S K M N).SZ ↔ Einv M N *ᵥ v ∈ perp (S.prod K).SZ := by
    show v ∈ perp ((prodSub S.SZ K.SZ).map (matEinvT M N).mulVecLin) ↔ _
    rw [mem_perp_map, matEinvT_eq, Matrix.transpose_transpose]
    rfl
  have h2 : w ∈ perp (coupledCode S K M N).SX ↔ (matE M N)ᵀ *ᵥ w ∈ perp (S.prod K).SX := by
    show w ∈ perp ((prodSub S.SX K.SX).map (matE M N).mulVecLin) ↔ _
    rw [mem_perp_map]
    rfl
  have h3 : v ∈ (coupledCode S K M N).SX ↔ Einv M N *ᵥ v ∈ (S.prod K).SX := by
    show v ∈ (prodSub S.SX K.SX).map (matE M N).mulVecLin ↔ _
    rw [mem_map_iff (matE M N) (Einv M N) (Einv_mul_E M N) (E_mul_Einv M N)]
    rfl
  have h4 : w ∈ (coupledCode S K M N).SZ ↔ (matE M N)ᵀ *ᵥ w ∈ (S.prod K).SZ := by
    show w ∈ (prodSub S.SZ K.SZ).map (matEinvT M N).mulVecLin ↔ _
    rw [mem_map_iff (matEinvT M N) (matE M N)ᵀ (ET_mul_EinvT M N) (EinvT_mul_ET M N)]
    rfl
  rw [h1, h2, h3, h4]

lemma partsMet_transport (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2))
    (hdisj : SetsDisjoint M) (hN : N = 0 ∨ ∀ q i, N q i = 1 → M i q = 1) (v w : BVec (σ ⊕ κ)) :
    CSSCode.partsMet (partitionF M) (pauliSupp (Einv M N *ᵥ v) ((matE M N)ᵀ *ᵥ w)) =
      CSSCode.partsMet (partitionF M) (pauliSupp v w) := by
  rw [partsMet_pauliSupp, partsMet_pauliSupp,
    image_supp_mulVec_eq (partitionF M) (Einv M N) (matE M N) (partLocal_Einv M N hdisj hN)
      (partLocal_matE M N hdisj hN) (E_mul_Einv M N),
    image_supp_mulVec_eq (partitionF M) (matE M N)ᵀ (matEinvT M N)
      (partLocal_matE M N hdisj hN).transpose
      (by rw [matEinvT_eq]; exact (partLocal_Einv M N hdisj hN).transpose) (EinvT_mul_ET M N)]

lemma partDist_coupled (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2))
    (N : Matrix κ σ (ZMod 2)) (hdisj : SetsDisjoint M)
    (hN : N = 0 ∨ ∀ q i, N q i = 1 → M i q = 1) :
    (coupledCode S K M N).partDist (partitionF M) = (S.prod K).partDist (partitionF M) := by
  unfold CSSCode.partDist
  apply le_antisymm
  · apply le_iInf₂
    rintro ⟨x, z⟩ hxz
    have hQ : (coupledCode S K M N).IsNontrivialLogical (matE M N *ᵥ x) (matEinvT M N *ᵥ z) := by
      rw [nontrivial_iff, Matrix.mulVec_mulVec, Einv_mul_E, Matrix.one_mulVec,
        Matrix.mulVec_mulVec, ET_mul_EinvT, Matrix.one_mulVec]
      exact hxz
    calc _ ≤ (CSSCode.partsMet (partitionF M) (pauliSupp (matE M N *ᵥ x) (matEinvT M N *ᵥ z))
          : ℕ∞) := iInf₂_le ((matE M N *ᵥ x), (matEinvT M N *ᵥ z)) hQ
      _ = _ := by
        rw [← partsMet_transport M N hdisj hN, Matrix.mulVec_mulVec, Einv_mul_E,
          Matrix.one_mulVec, Matrix.mulVec_mulVec, ET_mul_EinvT, Matrix.one_mulVec]
  · apply le_iInf₂
    rintro ⟨v, w⟩ hvw
    have hP := (nontrivial_iff S K M N v w).mp hvw
    calc _ ≤ (CSSCode.partsMet (partitionF M) (pauliSupp (Einv M N *ᵥ v) ((matE M N)ᵀ *ᵥ w))
          : ℕ∞) := iInf₂_le ((Einv M N *ᵥ v), ((matE M N)ᵀ *ᵥ w)) hP
      _ = _ := by rw [partsMet_transport M N hdisj hN]

end Coupled

section Product

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

lemma joinVec_parts (x : BVec (σ ⊕ κ)) :
    joinVec (fun i => x (Sum.inl i)) (fun q => x (Sum.inr q)) = x := by
  funext j; cases j <;> rfl

lemma joinVec_dot (a a' : BVec σ) (u u' : BVec κ) :
    joinVec a u ⬝ᵥ joinVec a' u' = a ⬝ᵥ a' + u ⬝ᵥ u' := by
  simp [joinVec, dotProduct, Fintype.sum_sum_type]

lemma mem_prodSub (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) :
    x ∈ prodSub A B ↔ (fun i => x (Sum.inl i)) ∈ A ∧ (fun q => x (Sum.inr q)) ∈ B := by
  simp only [prodSub, Submodule.mem_inf, Submodule.mem_comap]
  rfl

lemma mem_prodSub_join (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (a : BVec σ) (u : BVec κ) : joinVec a u ∈ prodSub A B ↔ a ∈ A ∧ u ∈ B := by
  rw [mem_prodSub]; rfl

lemma perp_prodSub_left (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) (h : x ∈ perp (prodSub A B)) : (fun i => x (Sum.inl i)) ∈ perp A := by
  rw [mem_perp] at h ⊢
  intro y hy
  have := h (joinVec y 0) ((mem_prodSub_join _ _ _ _).mpr ⟨hy, Submodule.zero_mem _⟩)
  rw [← joinVec_parts x, joinVec_dot] at this
  simpa using this

lemma perp_prodSub_right (A : Submodule (ZMod 2) (BVec σ)) (B : Submodule (ZMod 2) (BVec κ))
    (x : BVec (σ ⊕ κ)) (h : x ∈ perp (prodSub A B)) : (fun q => x (Sum.inr q)) ∈ perp B := by
  rw [mem_perp] at h ⊢
  intro y hy
  have := h (joinVec 0 y) ((mem_prodSub_join _ _ _ _).mpr ⟨Submodule.zero_mem _, hy⟩)
  rw [← joinVec_parts x, joinVec_dot] at this
  simpa using this

lemma join_mem_perp {A : Submodule (ZMod 2) (BVec σ)} {B : Submodule (ZMod 2) (BVec κ)}
    {a : BVec σ} {u : BVec κ} (ha : a ∈ perp A) (hu : u ∈ perp B) :
    joinVec a u ∈ perp (prodSub A B) := by
  rw [mem_perp]
  intro y hy
  rw [mem_prodSub] at hy
  rw [← joinVec_parts y, joinVec_dot, (mem_perp _ _).mp ha _ hy.1, (mem_perp _ _).mp hu _ hy.2,
    add_zero]

lemma wt_le_pauliSupp {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : BVec ι) :
    wt a ≤ (pauliSupp a b).card := by
  apply Finset.card_le_card
  intro i hi
  simp only [supp, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Or.inl hi

lemma wt_le_pauliSupp' {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : BVec ι) :
    wt b ≤ (pauliSupp a b).card := by
  apply Finset.card_le_card
  intro i hi
  simp only [supp, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact Or.inr hi

lemma partsMet_ge_seed (M : Matrix σ κ (ZMod 2)) (x z : BVec (σ ⊕ κ)) :
    (pauliSupp (fun i => x (Sum.inl i)) (fun i => z (Sum.inl i))).card ≤
      CSSCode.partsMet (partitionF M) (pauliSupp x z) := by
  unfold CSSCode.partsMet
  have hsub : (pauliSupp (fun i => x (Sum.inl i)) (fun i => z (Sum.inl i))).image
      (fun i => (Sum.inl i : σ ⊕ κ)) ⊆ (pauliSupp x z).image (partitionF M) := by
    intro c hc
    simp only [Finset.mem_image, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    obtain ⟨i, hi, rfl⟩ := hc
    exact ⟨Sum.inl i, hi, rfl⟩
  calc _ = ((pauliSupp (fun i => x (Sum.inl i)) (fun i => z (Sum.inl i))).image
        (fun i => (Sum.inl i : σ ⊕ κ))).card :=
        (Finset.card_image_of_injective _ Sum.inl_injective).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma partsMet_ge_kernel (M : Matrix σ κ (ZMod 2)) (x z : BVec (σ ⊕ κ)) :
    CSSCode.partsMet (fun q => partitionF M (Sum.inr q))
        (pauliSupp (fun q => x (Sum.inr q)) (fun q => z (Sum.inr q))) ≤
      CSSCode.partsMet (partitionF M) (pauliSupp x z) := by
  unfold CSSCode.partsMet
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_image, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  obtain ⟨q, hq, rfl⟩ := hc
  exact ⟨Sum.inr q, hq, rfl⟩

lemma partsMet_seed_le (M : Matrix σ κ (ZMod 2)) (a b : BVec σ) :
    CSSCode.partsMet (partitionF M) (pauliSupp (joinVec a (0 : BVec κ)) (joinVec b 0)) ≤
      (pauliSupp a b).card := by
  unfold CSSCode.partsMet
  have hsub : (pauliSupp (joinVec a (0 : BVec κ)) (joinVec b 0)).image (partitionF M) ⊆
      (pauliSupp a b).image (fun i => (Sum.inl i : σ ⊕ κ)) := by
    intro c hc
    simp only [Finset.mem_image, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    obtain ⟨d, hd, rfl⟩ := hc
    rcases d with i | q
    · exact ⟨i, hd, rfl⟩
    · simp [joinVec] at hd
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

lemma partsMet_kernel_le (M : Matrix σ κ (ZMod 2)) (a b : BVec κ) :
    CSSCode.partsMet (partitionF M) (pauliSupp (joinVec (0 : BVec σ) a) (joinVec 0 b)) ≤
      CSSCode.partsMet (fun q => partitionF M (Sum.inr q)) (pauliSupp a b) := by
  unfold CSSCode.partsMet
  apply Finset.card_le_card
  intro c hc
  simp only [Finset.mem_image, pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  obtain ⟨d, hd, rfl⟩ := hc
  rcases d with i | q
  · simp [joinVec] at hd
  · exact ⟨q, hd, rfl⟩

lemma partDist_prod (S : CSSCode σ) (K : CSSCode κ) (M : Matrix σ κ (ZMod 2)) :
    (S.prod K).partDist (partitionF M) =
      min S.dist (K.partDist fun q => partitionF M (Sum.inr q)) := by
  apply le_antisymm
  · apply le_min
    · rw [CSSCode.dist]
      apply le_min
      · apply le_iInf₂
        intro a ha
        have hnt : (S.prod K).IsNontrivialLogical (joinVec a 0) (joinVec 0 0) := by
          refine ⟨join_mem_perp ha.1 (Submodule.zero_mem _),
            join_mem_perp (Submodule.zero_mem _) (Submodule.zero_mem _), ?_⟩
          rintro ⟨h1, -⟩
          exact ha.2 ((mem_prodSub_join _ _ _ _).mp h1).1
        calc (S.prod K).partDist (partitionF M)
            ≤ (CSSCode.partsMet (partitionF M) (pauliSupp (joinVec a 0) (joinVec 0 0)) : ℕ∞) :=
              iInf₂_le ((joinVec a 0), (joinVec 0 0)) hnt
          _ ≤ (wt a : ℕ∞) := by
              have h1 := partsMet_seed_le (κ := κ) M a 0
              have h2 : (pauliSupp a (0 : BVec σ)).card = wt a := by
                unfold wt; congr 1; ext i; simp [pauliSupp, supp]
              exact_mod_cast h2 ▸ h1
      · apply le_iInf₂
        intro b hb
        have hnt : (S.prod K).IsNontrivialLogical (joinVec 0 0) (joinVec b 0) := by
          refine ⟨join_mem_perp (Submodule.zero_mem _) (Submodule.zero_mem _),
            join_mem_perp hb.1 (Submodule.zero_mem _), ?_⟩
          rintro ⟨-, h2⟩
          exact hb.2 ((mem_prodSub_join _ _ _ _).mp h2).1
        calc (S.prod K).partDist (partitionF M)
            ≤ (CSSCode.partsMet (partitionF M) (pauliSupp (joinVec 0 0) (joinVec b 0)) : ℕ∞) :=
              iInf₂_le ((joinVec 0 0), (joinVec b 0)) hnt
          _ ≤ (wt b : ℕ∞) := by
              have h1 := partsMet_seed_le (κ := κ) M 0 b
              have h2 : (pauliSupp (0 : BVec σ) b).card = wt b := by
                unfold wt; congr 1; ext i; simp [pauliSupp, supp]
              exact_mod_cast h2 ▸ h1
    · conv_rhs => unfold CSSCode.partDist
      apply le_iInf₂
      rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
      have hnt : (S.prod K).IsNontrivialLogical (joinVec 0 a) (joinVec 0 b) := by
        refine ⟨join_mem_perp (Submodule.zero_mem _) ha, join_mem_perp (Submodule.zero_mem _) hb,
          ?_⟩
        rintro ⟨h1, h2⟩
        exact hab ⟨((mem_prodSub_join _ _ _ _).mp h1).2, ((mem_prodSub_join _ _ _ _).mp h2).2⟩
      calc (S.prod K).partDist (partitionF M)
          ≤ (CSSCode.partsMet (partitionF M) (pauliSupp (joinVec 0 a) (joinVec 0 b)) : ℕ∞) :=
            iInf₂_le ((joinVec 0 a), (joinVec 0 b)) hnt
        _ ≤ _ := by exact_mod_cast partsMet_kernel_le M a b
  · unfold CSSCode.partDist
    apply le_iInf₂
    rintro ⟨x, z⟩ ⟨hx, hz, hnt⟩
    have hxS := perp_prodSub_left _ _ x hx
    have hxK := perp_prodSub_right _ _ x hx
    have hzS := perp_prodSub_left _ _ z hz
    have hzK := perp_prodSub_right _ _ z hz
    by_cases hseed : (fun i => x (Sum.inl i)) ∈ S.SX ∧ (fun i => z (Sum.inl i)) ∈ S.SZ
    · have hker : K.IsNontrivialLogical (fun q => x (Sum.inr q)) (fun q => z (Sum.inr q)) := by
        refine ⟨hxK, hzK, ?_⟩
        rintro ⟨h1, h2⟩
        exact hnt ⟨(mem_prodSub _ _ _).mpr ⟨hseed.1, h1⟩, (mem_prodSub _ _ _).mpr ⟨hseed.2, h2⟩⟩
      calc min S.dist (⨅ p ∈ {p : BVec κ × BVec κ | K.IsNontrivialLogical p.1 p.2},
            (CSSCode.partsMet (fun q => partitionF M (Sum.inr q)) (pauliSupp p.1 p.2) : ℕ∞))
          ≤ ⨅ p ∈ {p : BVec κ × BVec κ | K.IsNontrivialLogical p.1 p.2},
            (CSSCode.partsMet (fun q => partitionF M (Sum.inr q)) (pauliSupp p.1 p.2) : ℕ∞) :=
            min_le_right _ _
        _ ≤ (CSSCode.partsMet (fun q => partitionF M (Sum.inr q))
              (pauliSupp (fun q => x (Sum.inr q)) (fun q => z (Sum.inr q))) : ℕ∞) :=
            iInf₂_le ((fun q => x (Sum.inr q)), (fun q => z (Sum.inr q))) hker
        _ ≤ _ := by exact_mod_cast partsMet_ge_kernel M x z
    · have hS : S.dist ≤
          ((pauliSupp (fun i => x (Sum.inl i)) (fun i => z (Sum.inl i))).card : ℕ∞) := by
        rw [not_and_or] at hseed
        rcases hseed with h | h
        · calc S.dist ≤ S.dX := min_le_left _ _
            _ ≤ (wt (fun i => x (Sum.inl i)) : ℕ∞) := iInf₂_le _ ⟨hxS, h⟩
            _ ≤ _ := by exact_mod_cast wt_le_pauliSupp _ _
        · calc S.dist ≤ S.dZ := min_le_right _ _
            _ ≤ (wt (fun i => z (Sum.inl i)) : ℕ∞) := iInf₂_le _ ⟨hzS, h⟩
            _ ≤ _ := by exact_mod_cast wt_le_pauliSupp' _ _
      calc _ ≤ S.dist := min_le_left _ _
        _ ≤ _ := hS
        _ ≤ _ := by exact_mod_cast partsMet_ge_seed M x z

lemma partDist_top (K : CSSCode κ) (hK0 : K.IsStabilizerState) {β : Type*} [DecidableEq β]
    (B : κ → β) : K.partDist B = ⊤ := by
  apply le_antisymm le_top
  unfold CSSCode.partDist
  apply le_iInf₂
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  exfalso
  apply hab
  have hSX : K.SX = perp K.SZ := hK0
  refine ⟨hSX ▸ ha, ?_⟩
  have : perp K.SX = K.SZ := by rw [hSX, perp_perp]
  exact this ▸ hb

end Product

end EqA6Aux

open EqA6Aux in
/-- Eq. (A6) (Appendix A 4, p. 17). At `N = 0` and for disjoint sets `F_i`,
`d_part(Q; B) = min{d(S), d_part(K; B_K)}`, where `B` is the partition into the sets `F_i` and
singletons for the other kernel qubits and `B_K` groups the kernel qubits of each `F_i` and keeps
every kernel qubit outside the sets as a singleton; a kernel without logical qubits contributes
`∞`. The same holds at `N ≠ 0` when every CNOT of `V_N` stays inside one set `F_i`. -/
theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (hdisj : SetsDisjoint M)
    (hN : N = 0 ∨ ∀ q i, N q i = 1 → M i q = 1) :
    (coupledCode S K M N).partDist (partitionF M) =
      min S.dist (K.partDist fun q => partitionF M (Sum.inr q)) ∧
    (K.IsStabilizerState → K.partDist (fun q => partitionF M (Sum.inr q)) = ⊤) :=
  ⟨by rw [partDist_coupled S K M N hdisj hN, partDist_prod S K M],
    fun hK0 => partDist_top K hK0 _⟩
