-- Prove2me | solution 1 for TransducerLCU.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Yuxin
-- created : 2026-12-12T19:48:32.534811+00:00
-- url     : https://prove2.me/submissions/90f1fdb6-fb9f-46eb-ab1e-ba0822a3c91c

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open TransducerLCU

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

private theorem norm_add_one_lower_bound {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (M : Matrix κ κ ℂ) (hM : M.PosSemidef) :
    ‖M‖ ≤ ‖M + 1‖ - 1 := by
  classical
  let eig := hM.isHermitian.eigenvalues
  let U := hM.isHermitian.eigenvectorUnitary
  let φ : Matrix κ κ ℂ ≃⋆ₐ[ℂ] Matrix κ κ ℂ := Unitary.conjStarAlgAut ℂ _ U
  have hn (A : Matrix κ κ ℂ) : ‖φ A‖ = ‖A‖ := by
    change ‖(U : Matrix κ κ ℂ) * A * (↑(star U) : Matrix κ κ ℂ)‖ = _
    exact (CStarRing.norm_mul_coe_unitary ((U : Matrix κ κ ℂ) * A) (star U)).trans
      (CStarRing.norm_coe_unitary_mul U A)
  let d : κ → ℂ := fun i => (eig i : ℂ)
  have heq : M = φ (Matrix.diagonal d) := hM.isHermitian.spectral_theorem
  have hplus : M + 1 = φ (Matrix.diagonal fun i => ((eig i + 1 : ℝ) : ℂ)) := by
    rw [heq]
    have hd : (fun i => ((eig i + 1 : ℝ) : ℂ)) = d + 1 := by
      funext i
      simp [d]
    have hadd :=
      map_add (Matrix.diagonalAlgHom (n := κ) (α := ℂ) ℂ) d (1 : κ → ℂ)
    change Matrix.diagonal (d + 1) = Matrix.diagonal d + Matrix.diagonal (1 : κ → ℂ) at hadd
    rw [hd, hadd, Matrix.diagonal_one', map_add, map_one]
  rw [hplus, hn, Matrix.l2_opNorm_diagonal, heq, hn, Matrix.l2_opNorm_diagonal]
  let g : κ → ℂ := fun i => ((eig i + 1 : ℝ) : ℂ)
  have hb (i : κ) : eig i + 1 ≤ ‖g‖ := by
    have h := norm_le_pi_norm g i
    change ‖((eig i + 1 : ℝ) : ℂ)‖ ≤ ‖g‖ at h
    rwa [Complex.norm_real, Real.norm_of_nonneg (by linarith [hM.eigenvalues_nonneg i] :
      0 ≤ eig i + 1)] at h
  have h0 : 0 ≤ ‖g‖ - 1 := by
    obtain ⟨i⟩ := ‹Nonempty κ›
    linarith [hb i, hM.eigenvalues_nonneg i]
  apply (pi_norm_le_iff_of_nonneg h0).2
  intro i
  have hh : ‖d i‖ = eig i := by
    change ‖(eig i : ℂ)‖ = eig i
    rw [Complex.norm_real, Real.norm_of_nonneg (hM.eigenvalues_nonneg i)]
  rw [hh]
  linarith [hb i]

theorem solution {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (V : Matrix ι ι ℂ) (Γ : Matrix κ ι ℂ)
    (hS : IsTransducer S V Γ) (hT : IsUnit (1 - tBlock S)) :
    (V ∈ Matrix.unitaryGroup ι ℂ ∧ V = dBlock S + eBlock S * (1 - tBlock S)⁻¹ * bBlock S) ∧
      Γ = (1 - tBlock S)⁻¹ * bBlock S ∧
      (eBlock S * (1 - tBlock S)⁻¹ = V * Γᴴ ∧
        Γ * Γᴴ = (1 - tBlock S)⁻¹ + (1 - (tBlock S)ᴴ)⁻¹ - 1) ∧
      (Nonempty κ → wComplexity Γ ≤ 2 * resolventNorm S - 1) := by
  classical
  let D := dBlock S
  let E := eBlock S
  let B := bBlock S
  let T := tBlock S
  let R := (1 - T)⁻¹
  let J := Matrix.fromRows (1 : Matrix ι ι ℂ) Γ
  let J' := Matrix.fromRows V Γ
  have hSJ : S * J = J' := hS.2
  have hSl : Sᴴ * S = 1 := Matrix.mem_unitaryGroup_iff'.mp hS.1
  have hSr : S * Sᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hS.1
  have hpub : D + E * Γ = V := by
    ext i j
    have h := congrFun (congrFun hS.2 (Sum.inl i)) j
    simpa [D, E, dBlock, eBlock, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.one_apply,
      mul_ite, Finset.sum_ite_eq'] using h
  have hpriv : B + T * Γ = Γ := by
    ext i j
    have h := congrFun (congrFun hS.2 (Sum.inr i)) j
    simpa [B, T, bBlock, tBlock, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.one_apply,
      mul_ite, Finset.sum_ite_eq'] using h
  have hequiv : J'ᴴ * J' = Jᴴ * J := by
    rw [← hSJ, Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc Jᴴ _ S, hSl, Matrix.mul_one]
  have hVl : Vᴴ * V = 1 := by
    dsimp only [J, J'] at hequiv
    simp only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows, Matrix.conjTranspose_one, Matrix.one_mul] at hequiv
    exact add_right_cancel hequiv
  have hV : V ∈ Matrix.unitaryGroup ι ℂ := Matrix.mem_unitaryGroup_iff'.mpr hVl
  have hVr : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  have hSBack : Sᴴ * J' = J := by
    rw [← hSJ, ← Matrix.mul_assoc, hSl, Matrix.one_mul]
  have hBack : Eᴴ * V + Tᴴ * Γ = Γ := by
    ext i j
    have h := congrFun (congrFun hSBack (Sum.inr i)) j
    simpa [E, T, J, J', eBlock, tBlock, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.conjTranspose_apply] using h
  have hDet : IsUnit (1 - T).det := (Matrix.isUnit_iff_isUnit_det (1 - T)).mp hT
  have hRl : R * (1 - T) = 1 := Matrix.nonsing_inv_mul _ hDet
  have hRr : (1 - T) * R = 1 := Matrix.mul_nonsing_inv _ hDet
  have hB : B = (1 - T) * Γ := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    exact eq_sub_of_add_eq hpriv
  have hΓ : Γ = R * B := by rw [hB, ← Matrix.mul_assoc, hRl, Matrix.one_mul]
  have hER : E * R = V * Γᴴ := by
    have hAdj := congrArg Matrix.conjTranspose hBack
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at hAdj
    have hvE : Vᴴ * E = Γᴴ * (1 - T) := by
      rw [Matrix.mul_sub, Matrix.mul_one]
      exact eq_sub_of_add_eq hAdj
    have hE : E = (V * Γᴴ) * (1 - T) := by
      rw [Matrix.mul_assoc, ← hvE, ← Matrix.mul_assoc, hVr, Matrix.one_mul]
    rw [hE, Matrix.mul_assoc, hRr, Matrix.mul_one]
  have hBB : B * Bᴴ + T * Tᴴ = 1 := by
    ext i j
    have h := congrFun (congrFun hSr (Sum.inr i)) (Sum.inr j)
    simpa [B, T, bBlock, tBlock, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  have hRT : R * T = R - 1 := by
    have h : R - R * T = 1 := by
      have hh := hRl
      rw [Matrix.mul_sub, Matrix.mul_one] at hh
      exact hh
    rw [← h, sub_sub_cancel]
  have hRR : Γ * Γᴴ = R + Rᴴ - 1 := by
    calc
      Γ * Γᴴ = (R * B) * (R * B)ᴴ := by rw [← hΓ]
      _ = (R * (B * Bᴴ)) * Rᴴ := by rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
      _ = (R * (1 - T * Tᴴ)) * Rᴴ := by rw [eq_sub_of_add_eq hBB]
      _ = R * Rᴴ - (R * T) * (R * T)ᴴ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hRT, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
        noncomm_ring
  have hRa : Rᴴ = (1 - Tᴴ)⁻¹ := by
    change ((1 - T)⁻¹)ᴴ = _
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  refine ⟨⟨hV, ?_⟩, hΓ, ⟨hER, by rw [hRR, hRa]⟩, ?_⟩
  · change V = D + E * R * B
    rw [Matrix.mul_assoc, ← hΓ, hpub]
  · intro hn
    have : Nonempty κ := hn
    have hpos : (Γ * Γᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
    have hNormΓ : ‖Γ * Γᴴ‖ = wComplexity Γ := by
      calc
        ‖Γ * Γᴴ‖ = ‖(Γᴴ)ᴴ * Γᴴ‖ := by rw [Matrix.conjTranspose_conjTranspose]
        _ = ‖Γᴴ‖ * ‖Γᴴ‖ := Matrix.l2_opNorm_conjTranspose_mul_self _
        _ = wComplexity Γ := by rw [Matrix.l2_opNorm_conjTranspose, wComplexity, pow_two]
    have h := norm_add_one_lower_bound (Γ * Γᴴ) hpos
    rw [hNormΓ, hRR, sub_add_cancel] at h
    have hupper := norm_add_le R Rᴴ
    rw [Matrix.l2_opNorm_conjTranspose] at hupper
    change wComplexity Γ ≤ 2 * ‖R‖ - 1
    linarith
