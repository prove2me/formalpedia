-- Prove2me | solution 1 for TransducerLCU.padTransducerSelectSandwich
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-13T13:54:46.737233+00:00
-- url     : https://prove2.me/submissions/29513048-9ddb-4898-9e1a-ef9dbd4a145b

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private def blockSum {A B : Type} (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    Matrix (A ⊕ B) (A ⊕ B) ℂ := Matrix.fromBlocks M 0 0 N

private theorem blockSum_mul {A B : Type} [Fintype A] [Fintype B]
    (M M' : Matrix A A ℂ) (N N' : Matrix B B ℂ) :
    blockSum M N * blockSum M' N' = blockSum (M * M') (N * N') := by
  simp [blockSum, Matrix.fromBlocks_multiply]

private theorem blockSum_star {A B : Type} (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    (blockSum M N)ᴴ = blockSum Mᴴ Nᴴ := by
  simp [blockSum, Matrix.fromBlocks_conjTranspose]

private theorem blockSum_one {A B : Type} [DecidableEq A] [DecidableEq B] :
    blockSum (1 : Matrix A A ℂ) (1 : Matrix B B ℂ) = 1 :=
  Matrix.fromBlocks_one

private theorem blockSum_unitary {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ)
    (hM : M ∈ Matrix.unitaryGroup A ℂ) (hN : N ∈ Matrix.unitaryGroup B ℂ) :
    blockSum M N ∈ Matrix.unitaryGroup (A ⊕ B) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change blockSum M N * (blockSum M N)ᴴ = 1
  have hM' : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM
  have hN' : N * Nᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hN
  rw [blockSum_star, blockSum_mul, hM', hN', blockSum_one]

private theorem unitarySub {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix B B ℂ) (e : A ≃ B) (h : M ∈ Matrix.unitaryGroup B ℂ) :
    M.submatrix e e ∈ Matrix.unitaryGroup A ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change M.submatrix e e * (M.submatrix e e)ᴴ = 1
  have h' : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp h
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, h', Matrix.submatrix_one_equiv]

private theorem blockSum_psd {A B : Type}
    [Fintype A] [Fintype B] {M : Matrix A A ℂ} {N : Matrix B B ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (blockSum M N).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM hN ⊢
  constructor
  · rw [Matrix.IsHermitian, blockSum_star, hM.1.eq, hN.1.eq]
  · intro x
    rw [blockSum, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
    have hsA : star x ∘ Sum.inl = star (x ∘ Sum.inl) := by
      funext a
      rfl
    have hsB : star x ∘ Sum.inr = star (x ∘ Sum.inr) := by
      funext b
      rfl
    rw [hsA, hsB]
    simpa only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr] using
      add_nonneg (hM.2 (x ∘ Sum.inl)) (hN.2 (x ∘ Sum.inr))

private theorem norm_blockSum_le {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) :
    ‖blockSum M N‖ ≤ max ‖M‖ ‖N‖ := by
  let c : ℝ := max ‖M‖ ‖N‖
  have hc : 0 ≤ c := le_trans (norm_nonneg M) (le_max_left _ _)
  have hcM : ‖Mᴴ * M‖ ≤ c ^ 2 := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg M) (le_max_left _ _) 2
  have hcN : ‖Nᴴ * N‖ ≤ c ^ 2 := by
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two]
    exact pow_le_pow_left₀ (norm_nonneg N) (le_max_right _ _) 2
  have hM := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg c)
    (Matrix.posSemidef_conjTranspose_mul_self M).nonneg).1 hcM
  have hN := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg c)
    (Matrix.posSemidef_conjTranspose_mul_self N).nonneg).1 hcN
  have h := blockSum_psd (Matrix.le_iff.mp hM) (Matrix.le_iff.mp hN)
  have hUpper : (blockSum M N)ᴴ * blockSum M N ≤
      algebraMap ℝ (Matrix (A ⊕ B) (A ⊕ B) ℂ) (c ^ 2) := by
    apply Matrix.le_iff.mpr
    rw [blockSum_star, blockSum_mul]
    have heq : algebraMap ℝ (Matrix (A ⊕ B) (A ⊕ B) ℂ) (c ^ 2) -
        blockSum (Mᴴ * M) (Nᴴ * N) =
        blockSum (algebraMap ℝ (Matrix A A ℂ) (c ^ 2) - Mᴴ * M)
          (algebraMap ℝ (Matrix B B ℂ) (c ^ 2) - Nᴴ * N) := by
      ext a b <;> cases a <;> cases b <;>
        simp [blockSum, Algebra.algebraMap_eq_smul_one, Matrix.one_apply]
    rw [heq]
    exact h
  have hPos := (Matrix.posSemidef_conjTranspose_mul_self (blockSum M N)).nonneg
  have hNorm :=
    (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg c) hPos).2 hUpper
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two] at hNorm
  exact (sq_le_sq₀ (norm_nonneg _) hc).mp hNorm

private theorem norm_relabel {A B : Type}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (M : Matrix B B ℂ) (e : A ≃ B) :
    ‖M.submatrix e e‖ = ‖M‖ := by
  let F : Matrix B B ℂ ≃⋆ₐ[ℂ] Matrix A A ℂ :=
    { Matrix.reindexAlgEquiv ℂ ℂ e.symm with
      map_star' := by intro V; rfl
      map_smul' := by intro c V; rfl }
  exact StarAlgEquiv.norm_map F M

private theorem norm_one_le {I : Type} [Fintype I] [DecidableEq I] :
    ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix I I ℂ)
  simp only [Matrix.conjTranspose_one, one_mul] at h
  nlinarith [sq_nonneg (‖(1 : Matrix I I ℂ)‖ - 1)]

private theorem inverse_blocks {B J : Type}
    [Fintype B] [DecidableEq B] [Fintype J] [DecidableEq J]
    (M : Matrix B B ℂ) (hM : IsUnit M) :
    let L := blockSum M ((2 : ℂ) • (1 : Matrix J J ℂ))
    IsUnit L ∧ L⁻¹ = blockSum M⁻¹ ((1 / 2 : ℂ) • (1 : Matrix J J ℂ)) := by
  dsimp only
  let L := blockSum M ((2 : ℂ) • (1 : Matrix J J ℂ))
  let R := blockSum M⁻¹ ((1 / 2 : ℂ) • (1 : Matrix J J ℂ))
  have hl : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hr : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  have hLR : L * R = 1 := by
    dsimp only [L, R]
    rw [blockSum_mul, hl, Matrix.mul_smul, Matrix.smul_mul, one_mul, smul_smul]
    norm_num [blockSum_one]
  have hRL : R * L = 1 := by
    dsimp only [L, R]
    rw [blockSum_mul, hr, Matrix.mul_smul, Matrix.smul_mul, one_mul, smul_smul]
    norm_num [blockSum_one]
  exact ⟨⟨⟨L, R, hLR, hRL⟩, rfl⟩, Matrix.inv_eq_right_inv hLR⟩

private theorem extendedTransducer {A B J K : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (S : Matrix (A ⊕ B) (A ⊕ B) ℂ) (V : Matrix A A ℂ) (Γ : Matrix B A ℂ)
    (e : K ≃ B ⊕ J) (hS : IsTransducer S V Γ) (hInv : IsUnit (1 - tBlock S)) :
    let f : A ⊕ K ≃ (A ⊕ B) ⊕ J :=
      (Equiv.sumCongr (Equiv.refl A) e).trans (Equiv.sumAssoc A B J).symm
    let T := (blockSum S (-(1 : Matrix J J ℂ))).submatrix f f
    ∃ Ξ, IsTransducer T V Ξ ∧ IsUnit (1 - tBlock T) ∧
      resolventNorm T ≤ max (resolventNorm S) (1 / 2) ∧
      wComplexity Ξ ≤ wComplexity Γ := by
  dsimp only
  let f : A ⊕ K ≃ (A ⊕ B) ⊕ J :=
    (Equiv.sumCongr (Equiv.refl A) e).trans (Equiv.sumAssoc A B J).symm
  let T := (blockSum S (-(1 : Matrix J J ℂ))).submatrix f f
  let Ξ₀ : Matrix (B ⊕ J) A ℂ := Matrix.fromRows Γ 0
  let Ξ := Ξ₀.submatrix e id
  have hMinus : -(1 : Matrix J J ℂ) ∈ Matrix.unitaryGroup J ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change -(1 : Matrix J J ℂ) * (-(1 : Matrix J J ℂ))ᴴ = 1
    simp
  have hT : T ∈ Matrix.unitaryGroup _ ℂ :=
    unitarySub _ f (blockSum_unitary _ _ hS.1 hMinus)
  have hRows (U : Matrix A A ℂ) :
      Matrix.fromRows U Ξ =
        (Matrix.fromRows (Matrix.fromRows U Γ) (0 : Matrix J A ℂ)).submatrix f id := by
    ext a b
    cases a with
    | inl a => rfl
    | inr k =>
      change Ξ₀ (e k) b = _
      generalize h : e k = u
      cases u <;> simp [f, Ξ₀, h]
  have hStep : T * Matrix.fromRows (1 : Matrix A A ℂ) Ξ = Matrix.fromRows V Ξ := by
    rw [hRows 1, hRows V]
    unfold T
    rw [Matrix.submatrix_mul_equiv]
    congr 1
    simp [blockSum, Matrix.fromBlocks_mul_fromRows, hS.2]
  have hPriv : tBlock T = (blockSum (tBlock S) (-(1 : Matrix J J ℂ))).submatrix e e := by
    ext a b
    change blockSum S (-(1 : Matrix J J ℂ)) (f (.inr a)) (f (.inr b)) = _
    generalize h : e a = u
    generalize h' : e b = v
    cases u <;> cases v <;> simp [f, h, h', blockSum, tBlock, Matrix.toBlocks₂₂]
  let L := blockSum (1 - tBlock S) ((2 : ℂ) • (1 : Matrix J J ℂ))
  let R := blockSum (1 - tBlock S)⁻¹ ((1 / 2 : ℂ) • (1 : Matrix J J ℂ))
  have hBase : 1 - tBlock T = L.submatrix e e := by
    rw [hPriv, ← Matrix.submatrix_one_equiv e]
    unfold L
    ext a b
    simp only [Matrix.sub_apply, Matrix.submatrix_apply]
    rw [← blockSum_one (A := B) (B := J)]
    generalize h : e a = u
    generalize h' : e b = v
    cases u <;> cases v <;> simp [blockSum, sub_neg_eq_add, two_smul]
  obtain ⟨hL, hR⟩ := inverse_blocks (J := J) (1 - tBlock S) hInv
  have hL' : IsUnit (L.submatrix e e) := by
    exact hL.map (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toRingHom
  have hR' : (L.submatrix e e)⁻¹ = R.submatrix e e := by
    apply Matrix.inv_eq_right_inv
    have hR₀ : L⁻¹ = R := hR
    rw [Matrix.submatrix_mul_equiv, ← hR₀]
    rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det L).mp hL), Matrix.submatrix_one_equiv]
  have hNormR : ‖R‖ ≤ max (resolventNorm S) (1 / 2) := by
    apply (norm_blockSum_le _ _).trans
    apply max_le_max le_rfl
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num [norm_div]]
    simpa using mul_le_mul_of_nonneg_left (norm_one_le (I := J)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hGram : Ξᴴ * Ξ = Γᴴ * Γ := by
    unfold Ξ
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    unfold Ξ₀
    rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
    simp
  refine ⟨Ξ, ⟨hT, hStep⟩, (by rw [hBase]; exact hL'), ?_, ?_⟩
  · rw [resolventNorm, hBase, hR', norm_relabel]
    exact hNormR
  · rw [wComplexity, wComplexity, pow_two, pow_two,
      ← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self, hGram]

private abbrev Pad (O Aux : Type) (o₀ : O) := Aux × {o : O // o ≠ o₀}

private def oracleLayout {Aux Active O Spect : Type} [DecidableEq O]
    (o₀ : O) (slots : Active ≃ O × Spect) :
    (Aux ⊕ Active) ⊕ Pad O Aux o₀ ≃ O × (Aux ⊕ Spect) where
  toFun
    | .inl (.inl a) => (o₀, .inl a)
    | .inl (.inr x) => ((slots x).1, .inr (slots x).2)
    | .inr (a, o) => (o.1, .inl a)
  invFun
    | (o, .inl a) => if h : o = o₀ then .inl (.inl a) else .inr (a, ⟨o, h⟩)
    | (o, .inr k) => .inl (.inr (slots.symm (o, k)))
  left_inv := by
    rintro ((a | x) | ⟨a, ⟨o, ho⟩⟩)
    · simp
    · simp
    · simp [ho]
  right_inv := by
    rintro ⟨o, a | k⟩
    · by_cases h : o = o₀ <;> simp [h]
    · simp

private def activeFlag {Aux Spect : Type} : Aux ⊕ Spect → Bool
  | .inl _ => false
  | .inr _ => true

private theorem paddedCall {Aux Active O Spect : Type}
    [Fintype O] [DecidableEq O] [DecidableEq Aux] [DecidableEq Active] [DecidableEq Spect]
    (o₀ : O) (slots : Active ≃ O × Spect) (Q : Matrix O O ℂ) :
    callOp (oracleLayout (Aux := Aux) o₀ slots) false activeFlag Q =
      blockSum (blockSum (1 : Matrix Aux Aux ℂ) (callOp slots false (fun _ => true) Q))
        (1 : Matrix (Pad O Aux o₀) (Pad O Aux o₀) ℂ) := by
  letI : DecidableEq (Pad O Aux o₀) := inferInstanceAs (DecidableEq (Aux × {o : O // o ≠ o₀}))
  ext a b
  rcases a with (a | a) | ⟨a, ⟨oa, ha⟩⟩ <;> rcases b with (b | b) | ⟨b, ⟨ob, hb⟩⟩ <;>
    simp [callOp, controlledCall, oracleLayout, activeFlag, blockSum, Matrix.one_apply,
      and_comm, ← ite_and, *]
  · aesop

set_option maxHeartbeats 850000 in
theorem solution
    (Sys Priv Aux Active O Spect : Type)
    [Fintype Sys] [DecidableEq Sys] [Fintype Priv] [DecidableEq Priv]
    [Fintype Aux] [DecidableEq Aux] [Fintype Active] [DecidableEq Active]
    [Fintype O] [DecidableEq O] [Fintype Spect] [DecidableEq Spect]
    (layout : Aux ⊕ Active ≃ Sys ⊕ Priv) (slots : Active ≃ O × Spect)
    (hO : Nonempty O ∨ IsEmpty Aux)
    (G₀ G₁ : Matrix (Aux ⊕ Active) (Aux ⊕ Active) ℂ)
    (hG₀ : G₀ ∈ Matrix.unitaryGroup _ ℂ) (hG₁ : G₁ ∈ Matrix.unitaryGroup _ ℂ) :
    ∃ (n m : ℕ) (e : Sys ⊕ Fin n ≃ O × Fin m) (ctrl : Fin m → Bool)
      (W₀ W₁ : Matrix (Sys ⊕ Fin n) (Sys ⊕ Fin n) ℂ),
      W₀ ∈ Matrix.unitaryGroup _ ℂ ∧ W₁ ∈ Matrix.unitaryGroup _ ℂ ∧
      ∀ (Q : Matrix O O ℂ) (V : Matrix Sys Sys ℂ) (Γ : Matrix Priv Sys ℂ),
        let S := Matrix.reindex layout layout
          (G₁ * Matrix.fromBlocks 1 0 0 (callOp slots false (fun _ => true) Q) * G₀)
        let S' := W₁ * callOp e false ctrl Q * W₀
        IsTransducer S V Γ → IsUnit (1 - tBlock S) →
        ∃ Γ', IsTransducer S' V Γ' ∧ IsUnit (1 - tBlock S') ∧
          resolventNorm S' ≤ max (resolventNorm S) (1 / 2) ∧
          wComplexity Γ' ≤ wComplexity Γ := by
  classical
  by_cases hn : Nonempty O
  · let o₀ := Classical.choice hn
    let J := Pad O Aux o₀
    letI : Fintype J := inferInstanceAs (Fintype (Aux × {o : O // o ≠ o₀}))
    let n := Fintype.card (Priv ⊕ J)
    let m := Fintype.card (Aux ⊕ Spect)
    let ePriv : Fin n ≃ Priv ⊕ J := (Fintype.equivFin _).symm
    let eSpect : Aux ⊕ Spect ≃ Fin m := Fintype.equivFin _
    let f : Sys ⊕ Fin n ≃ (Sys ⊕ Priv) ⊕ J :=
      (Equiv.sumCongr (Equiv.refl Sys) ePriv).trans (Equiv.sumAssoc Sys Priv J).symm
    let b : Sys ⊕ Fin n ≃ (Aux ⊕ Active) ⊕ J :=
      f.trans (Equiv.sumCongr layout.symm (Equiv.refl J))
    let dst : (Aux ⊕ Active) ⊕ J ≃ O × (Aux ⊕ Spect) := oracleLayout o₀ slots
    let e : Sys ⊕ Fin n ≃ O × Fin m :=
      b.trans (dst.trans (Equiv.prodCongr (Equiv.refl O) eSpect))
    let ctrl : Fin m → Bool := fun k => activeFlag (eSpect.symm k)
    let W₀ := (blockSum G₀ (1 : Matrix J J ℂ)).submatrix b b
    let W₁ := (blockSum G₁ (-(1 : Matrix J J ℂ))).submatrix b b
    have hu1 : (1 : Matrix J J ℂ) ∈ Matrix.unitaryGroup J ℂ :=
      (Matrix.unitaryGroup J ℂ).one_mem
    have hu2 : -(1 : Matrix J J ℂ) ∈ Matrix.unitaryGroup J ℂ := by
      apply Matrix.mem_unitaryGroup_iff.mpr
      change -(1 : Matrix J J ℂ) * (-(1 : Matrix J J ℂ))ᴴ = 1
      simp
    refine ⟨n, m, e, ctrl, W₀, W₁, unitarySub _ b (blockSum_unitary _ _ hG₀ hu1),
      unitarySub _ b (blockSum_unitary _ _ hG₁ hu2), ?_⟩
    intro Q V Γ
    dsimp only
    intro hS hSInv
    let M : Matrix (Aux ⊕ Active) (Aux ⊕ Active) ℂ :=
      Matrix.fromBlocks 1 0 0 (callOp slots false (fun _ => true) Q)
    let S := Matrix.reindex layout layout (G₁ * M * G₀)
    have hcall : callOp e false ctrl Q = (callOp dst false activeFlag Q).submatrix b b := by
      ext a a'
      simp [callOp, controlledCall, e, ctrl, Function.comp_apply] <;> rfl
    have hPack :
        W₁ * callOp e false ctrl Q * W₀ = (blockSum S (-(1 : Matrix J J ℂ))).submatrix f f := by
      rw [hcall]
      change (blockSum G₁ (-(1 : Matrix J J ℂ))).submatrix b b *
        (callOp dst false activeFlag Q).submatrix b b *
        (blockSum G₀ (1 : Matrix J J ℂ)).submatrix b b = _
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      change (blockSum G₁ (-(1 : Matrix J J ℂ)) *
        callOp (oracleLayout o₀ slots) false activeFlag Q *
        blockSum G₀ (1 : Matrix J J ℂ)).submatrix b b = _
      rw [paddedCall o₀ slots Q]
      change (blockSum G₁ (-(1 : Matrix J J ℂ)) *
        blockSum M (1 : Matrix J J ℂ) *
        blockSum G₀ (1 : Matrix J J ℂ)).submatrix b b = _
      rw [blockSum_mul, blockSum_mul, mul_one, mul_one]
      ext a a'
      change blockSum (G₁ * M * G₀) (-(1 : Matrix J J ℂ))
        (b a) (b a') = blockSum S (-(1 : Matrix J J ℂ)) (f a) (f a')
      unfold b
      simp only [Equiv.trans_apply]
      generalize h : f a = u
      generalize h' : f a' = v
      cases u <;> cases v <;> rfl
    rw [hPack]
    exact extendedTransducer S V Γ ePriv hS hSInv
  · letI : IsEmpty O := not_nonempty_iff.mp hn
    letI : IsEmpty Aux := hO.resolve_left hn
    letI : IsEmpty Active := Function.isEmpty slots
    letI : IsEmpty (Sys ⊕ Priv) := Function.isEmpty layout.symm
    letI : IsEmpty Sys := Function.isEmpty (Sum.inl : Sys → Sys ⊕ Priv)
    let r : Sys ⊕ Fin 0 ≃ O × Fin 0 := Equiv.equivOfIsEmpty _ _
    refine ⟨0, 0, r, fun _ => false, 1, 1, (Matrix.unitaryGroup _ ℂ).one_mem,
      (Matrix.unitaryGroup _ ℂ).one_mem, ?_⟩
    intro Q V Γ
    dsimp only
    intro hS hInv
    refine ⟨0, ⟨?_, Subsingleton.elim _ _⟩, ?_, ?_, ?_⟩
    · have h : 1 * callOp r false (fun _ => false) Q * 1 =
          (1 : Matrix (Sys ⊕ Fin 0) (Sys ⊕ Fin 0) ℂ) := Subsingleton.elim _ _
      rw [h]
      exact (Matrix.unitaryGroup _ ℂ).one_mem
    · rw [Subsingleton.elim (1 - tBlock (1 * callOp r false (fun _ => false) Q * 1))
        (1 : Matrix (Fin 0) (Fin 0) ℂ)]
      exact isUnit_one
    · have h : resolventNorm (1 * callOp r false (fun _ => false) Q * 1) = 0 := by
        unfold resolventNorm
        have h0 : (1 - tBlock (1 * callOp r false (fun _ => false) Q * 1))⁻¹ =
            (0 : Matrix (Fin 0) (Fin 0) ℂ) := Subsingleton.elim _ _
        rw [h0, norm_zero]
      rw [h]
      exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (le_max_right _ _)
    · simpa only [wComplexity, norm_zero, zero_pow (show (2 : ℕ) ≠ 0 by decide)] using
        (sq_nonneg ‖Γ‖)
