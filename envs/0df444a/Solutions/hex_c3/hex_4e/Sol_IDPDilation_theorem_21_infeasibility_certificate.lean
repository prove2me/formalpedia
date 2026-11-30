-- Prove2me | solution 1 for IDPDilation.theorem_21_infeasibility_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:38:30.712996+00:00
-- url     : https://prove2.me/submissions/4e0c1395-db7b-4124-9f85-43d325b9a4ae

import Mathlib
import Theorems.hex_e5.hex_98.Thm_VanderbeiLP_StrictComp_farkas_lemma

open Matrix

/-- weak duality for recession directions -/
lemma ic_rec {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR : Fin nR → ℝ)
    (y : Fin k → ℝ) (x : Fin nR → ℝ) (hX : X.mulVec x = bR) (hY : Y.mulVec x = y)
    (h0 : 0 ≤ x) (hu : x ≤ uR) (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ)
    (hzu : zu ≤ 0) (hP : X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ 0) :
    bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu ≤ 0 := by
  have e1 : bR ⬝ᵥ zX = x ⬝ᵥ X.transpose.mulVec zX := by
    rw [← hX, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec,
      dotProduct_comm]
  have e2 : y ⬝ᵥ zY = x ⬝ᵥ Y.transpose.mulVec zY := by
    rw [← hY, Matrix.mulVec_transpose, dotProduct_comm, Matrix.dotProduct_mulVec,
      dotProduct_comm]
  rw [e1, e2]
  have key : x ⬝ᵥ X.transpose.mulVec zX + x ⬝ᵥ Y.transpose.mulVec zY + uR ⬝ᵥ zu =
      x ⬝ᵥ (X.transpose.mulVec zX + Y.transpose.mulVec zY + zu) + (uR - x) ⬝ᵥ zu := by
    simp only [dotProduct_add, sub_dotProduct]
    ring
  rw [key]
  have t1 : x ⬝ᵥ (X.transpose.mulVec zX + Y.transpose.mulVec zY + zu) ≤ 0 := by
    unfold dotProduct
    apply Finset.sum_nonpos
    intro j _
    exact mul_nonpos_of_nonneg_of_nonpos (h0 j) (hP j)
  have t2 : (uR - x) ⬝ᵥ zu ≤ 0 := by
    unfold dotProduct
    apply Finset.sum_nonpos
    intro j _
    have a := hu j
    have b := hzu j
    simp only [Pi.sub_apply, Pi.zero_apply] at a b ⊢
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) b
  linarith

lemma ic_alt {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR : Fin nR → ℝ) (y : Fin k → ℝ) :
    (¬ ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) ↔
      ∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
        zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ 0 ∧
        0 < bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu := by
  constructor
  swap
  · rintro ⟨zX, zY, zu, hzu, hP, hpos⟩ ⟨x, hX, hY, h0, hu⟩
    have := ic_rec X Y bR uR y x hX hY h0 hu zX zY zu hzu hP
    linarith
  intro hinf
  let A : Matrix (((Fin mR ⊕ Fin mR) ⊕ (Fin k ⊕ Fin k)) ⊕ (Fin nR ⊕ Fin nR)) (Fin nR) ℝ :=
    fun q j => match q with
      | Sum.inl (Sum.inl (Sum.inl i)) => X i j
      | Sum.inl (Sum.inl (Sum.inr i)) => -X i j
      | Sum.inl (Sum.inr (Sum.inl i)) => Y i j
      | Sum.inl (Sum.inr (Sum.inr i)) => -Y i j
      | Sum.inr (Sum.inl i) => if i = j then -1 else 0
      | Sum.inr (Sum.inr i) => if i = j then 1 else 0
  let b : (((Fin mR ⊕ Fin mR) ⊕ (Fin k ⊕ Fin k)) ⊕ (Fin nR ⊕ Fin nR)) → ℝ :=
    Sum.elim (Sum.elim (Sum.elim bR (-bR)) (Sum.elim y (-y))) (Sum.elim 0 uR)
  have hAx : ∀ x : Fin nR → ℝ, A *ᵥ x = Sum.elim (Sum.elim (Sum.elim (X *ᵥ x) (-(X *ᵥ x)))
      (Sum.elim (Y *ᵥ x) (-(Y *ᵥ x)))) (Sum.elim (-x) x) := by
    intro x
    funext q
    rcases q with ((i | i) | (i | i)) | (i | i) <;> simp [A, Matrix.mulVec, dotProduct]
  have hATp : ∀ p : (((Fin mR ⊕ Fin mR) ⊕ (Fin k ⊕ Fin k)) ⊕ (Fin nR ⊕ Fin nR)) → ℝ,
      Aᵀ *ᵥ p = Xᵀ *ᵥ (fun i => p (Sum.inl (Sum.inl (Sum.inl i))))
        - Xᵀ *ᵥ (fun i => p (Sum.inl (Sum.inl (Sum.inr i))))
        + Yᵀ *ᵥ (fun i => p (Sum.inl (Sum.inr (Sum.inl i))))
        - Yᵀ *ᵥ (fun i => p (Sum.inl (Sum.inr (Sum.inr i))))
        - (fun i => p (Sum.inr (Sum.inl i))) + (fun i => p (Sum.inr (Sum.inr i))) := by
    intro p
    rw [Matrix.mulVec_transpose]
    funext j
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, A, Pi.add_apply, Pi.sub_apply,
      Matrix.mulVec_transpose]
    simp [mul_comm]
    ring
  have hfeasA : ∀ x : Fin nR → ℝ, A *ᵥ x ≤ b ↔
      (X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) := by
    intro x
    rw [hAx]
    simp only [b, Sum.elim_le_elim_iff, neg_le_neg_iff, neg_nonpos]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      exact ⟨le_antisymm h1 h2, le_antisymm h3 h4, h5, h6⟩
    · rintro ⟨h1, h2, h5, h6⟩
      exact ⟨⟨⟨h1.le, h1.ge⟩, h2.le, h2.ge⟩, h5, h6⟩
  -- reindex to `Fin N`
  let e := Fintype.equivFin (((Fin mR ⊕ Fin mR) ⊕ (Fin k ⊕ Fin k)) ⊕ (Fin nR ⊕ Fin nR))
  let A' : Matrix (Fin (Fintype.card (((Fin mR ⊕ Fin mR) ⊕ (Fin k ⊕ Fin k)) ⊕
      (Fin nR ⊕ Fin nR)))) (Fin nR) ℝ := fun i j => A (e.symm i) j
  let b' := fun i => b (e.symm i)
  have hnot : ¬ ∃ x : Fin nR → ℝ, A' *ᵥ x ≤ b' := by
    rintro ⟨x, hx⟩
    apply hinf
    refine ⟨x, (hfeasA x).1 ?_⟩
    intro q
    have := hx (e q)
    simpa [A', b', Matrix.mulVec, dotProduct] using this
  obtain ⟨y', hy'A, hy'0, hy'b⟩ := (VanderbeiLP.StrictComp.farkas_lemma A' b').1 hnot
  let p := fun q => y' (e q)
  have hp0 : 0 ≤ p := fun q => hy'0 (e q)
  have hpA : Aᵀ *ᵥ p = 0 := by
    funext j
    have := congrFun hy'A j
    rw [Matrix.mulVec_transpose] at this ⊢
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, A'] at this ⊢
    rw [← this]
    exact (Equiv.sum_comp e.symm (fun q => p q * A q j)).symm.trans (by simp [p])
  have hpb : b ⬝ᵥ p < 0 := by
    have : b ⬝ᵥ p = b' ⬝ᵥ y' := by
      simp only [dotProduct, b']
      exact (Equiv.sum_comp e.symm (fun q => b q * p q)).symm.trans (by simp [p])
    rw [this]; exact hy'b
  set p1 : Fin mR → ℝ := fun i => p (Sum.inl (Sum.inl (Sum.inl i)))
  set p2 : Fin mR → ℝ := fun i => p (Sum.inl (Sum.inl (Sum.inr i)))
  set p3 : Fin k → ℝ := fun i => p (Sum.inl (Sum.inr (Sum.inl i)))
  set p4 : Fin k → ℝ := fun i => p (Sum.inl (Sum.inr (Sum.inr i)))
  set p5 : Fin nR → ℝ := fun i => p (Sum.inr (Sum.inl i))
  set p6 : Fin nR → ℝ := fun i => p (Sum.inr (Sum.inr i))
  have hPz : Xᵀ *ᵥ (p2 - p1) + Yᵀ *ᵥ (p4 - p3) + (-p6) = -p5 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
    rw [hATp] at hpA
    funext j
    have := congrFun hpA j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at this ⊢
    linarith
  have hval : bR ⬝ᵥ (p2 - p1) + y ⬝ᵥ (p4 - p3) + uR ⬝ᵥ (-p6) = -(b ⬝ᵥ p) := by
    simp only [b, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    simp only [Pi.sub_apply, mul_sub, mul_neg, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, neg_mul]
    ring
  refine ⟨p2 - p1, p4 - p3, -p6, ?_, ?_, ?_⟩
  · intro i
    have := hp0 (Sum.inr (Sum.inr i))
    simp only [Pi.neg_apply, Pi.zero_apply, p6] at this ⊢
    linarith
  · rw [hPz]
    intro j
    have := hp0 (Sum.inr (Sum.inl j))
    simp only [Pi.neg_apply, Pi.zero_apply, p5] at this ⊢
    linarith
  · rw [hval]; linarith

theorem solution {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR : Fin nR → ℝ) :
    (∀ y : Fin k → ℝ,
      (¬ ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) ↔
        ∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
          zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ 0 ∧
          0 < bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu) ∧
    ∀ F : Finset (Fin k → ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ F,
      (¬ ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) →
        ∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
          zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ 0 ∧
          (∀ i, |zX i| ≤ 1) ∧ (∀ i, |zY i| ≤ 1) ∧ (∀ i, |zu i| ≤ 1) ∧
          δ ≤ bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu := by
  refine ⟨ic_alt X Y bR uR, ?_⟩
  -- normalized certificates for one right-hand side
  have norm1 : ∀ y : Fin k → ℝ,
      (¬ ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) →
      ∃ d : ℝ, 0 < d ∧ ∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
          zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ 0 ∧
          (∀ i, |zX i| ≤ 1) ∧ (∀ i, |zY i| ≤ 1) ∧ (∀ i, |zu i| ≤ 1) ∧
          d ≤ bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu := by
    intro y hy
    obtain ⟨zX, zY, zu, hzu, hP, hpos⟩ := (ic_alt X Y bR uR y).1 hy
    set s : ℝ := ‖zX‖ + ‖zY‖ + ‖zu‖ + 1 with hs
    have hspos : 0 < s := by positivity
    refine ⟨(bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu) / s, div_pos hpos hspos,
      s⁻¹ • zX, s⁻¹ • zY, s⁻¹ • zu, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hspos.le) (hzu i)
    · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, ← smul_add, ← smul_add]
      intro j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hspos.le) (hP j)
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hspos]
      rw [inv_mul_le_iff₀ hspos, mul_one]
      have h1 : |zX i| ≤ ‖zX‖ := by
        have := norm_le_pi_norm zX i; rwa [Real.norm_eq_abs] at this
      have : 0 ≤ ‖zY‖ := norm_nonneg _
      have : 0 ≤ ‖zu‖ := norm_nonneg _
      linarith
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hspos]
      rw [inv_mul_le_iff₀ hspos, mul_one]
      have h1 : |zY i| ≤ ‖zY‖ := by
        have := norm_le_pi_norm zY i; rwa [Real.norm_eq_abs] at this
      have : 0 ≤ ‖zX‖ := norm_nonneg _
      have : 0 ≤ ‖zu‖ := norm_nonneg _
      linarith
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hspos]
      rw [inv_mul_le_iff₀ hspos, mul_one]
      have h1 : |zu i| ≤ ‖zu‖ := by
        have := norm_le_pi_norm zu i; rwa [Real.norm_eq_abs] at this
      have : 0 ≤ ‖zX‖ := norm_nonneg _
      have : 0 ≤ ‖zY‖ := norm_nonneg _
      linarith
    · simp only [dotProduct_smul, smul_eq_mul]
      rw [div_eq_inv_mul]
      ring_nf
      exact le_rfl
  intro F
  classical
  let d : (Fin k → ℝ) → ℝ := fun y =>
    if h : (¬ ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) then
      (norm1 y h).choose else 1
  have hd : ∀ y, 0 < d y := by
    intro y
    by_cases h : (¬ ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR)
    · have : d y = (norm1 y h).choose := dif_pos h
      rw [this]; exact (norm1 y h).choose_spec.1
    · have : d y = 1 := dif_neg h
      rw [this]; exact one_pos
  rcases F.eq_empty_or_nonempty with hF | hF
  · exact ⟨1, one_pos, by simp [hF]⟩
  obtain ⟨y0, -, hy0⟩ := F.exists_min_image d hF
  refine ⟨d y0, hd y0, fun y hy hinf => ?_⟩
  have hdy : d y = (norm1 y hinf).choose := dif_pos hinf
  obtain ⟨zX, zY, zu, h1, h2, h3, h4, h5, h6⟩ := (norm1 y hinf).choose_spec.2
  exact ⟨zX, zY, zu, h1, h2, h3, h4, h5, le_trans (hy0 y hy) (hdy ▸ h6)⟩
