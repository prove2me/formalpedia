-- Prove2me | solution 1 for LindbladQueryOptimal.Simulation.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:25:25.061942+00:00
-- url     : https://prove2.me/submissions/318df2d9-5243-494e-89b2-56e6dffea63e

import Definitions.hex_2c.hex_0c.Def_LindbladQueryOptimal_Simulation_Local

set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open LindbladQueryOptimal.Simulation ComplexOrder

lemma p12_unit {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (A : Matrix b a ℂ) :
    (1 + Aᴴ * A) * (1 + Aᴴ * A)⁻¹ = 1 ∧ (1 + Aᴴ * A)⁻¹ * (1 + Aᴴ * A) = 1 := by
  have h : (1 + Aᴴ * A).PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self A)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit
  exact ⟨Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩

lemma p12_inj0 {a b : Type} [DecidableEq a] :
    (inj0 : Matrix (Sum a b) a ℂ) = Matrix.fromRows 1 0 := by
  ext (x|x) y <;> simp [inj0, Matrix.one_apply]

lemma p12_inj1 {a b : Type} [DecidableEq b] :
    (inj1 : Matrix (Sum a b) b ℂ) = Matrix.fromRows 0 1 := by
  ext (x|x) y <;> simp [inj1, Matrix.one_apply]

lemma p12_nu (δ : ℝ) (_h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    nu δ = δ / (1 + Real.sqrt (1-δ))^2 ∧
    Real.sqrt (nu δ) = Real.sqrt δ / (1 + Real.sqrt (1-δ)) := by
  have hs := Real.sqrt_nonneg (1-δ)
  have hss : Real.sqrt (1-δ) ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have e : nu δ = δ / (1 + Real.sqrt (1-δ))^2 := by
    unfold nu; field_simp; nlinarith
  refine ⟨e, ?_⟩
  rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]

lemma p12_dil {a b : Type} [Fintype a] [Fintype b] (c : ℂ) (L : Matrix b a ℂ) :
    c • dilation L = Matrix.fromBlocks 0 (c • Lᴴ) (c • L) 0 := by
  simp [dilation, Matrix.fromBlocks_smul]

lemma p12_M {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (ℓ : Matrix b a ℂ) :
    (1 + Complex.I • dilation ℓ)⁻¹ * (Matrix.fromRows (1 : Matrix a a ℂ) (0 : Matrix b a ℂ)) =
      Matrix.fromRows ((1 + ℓᴴ * ℓ)⁻¹) ((-Complex.I) • (ℓ * (1 + ℓᴴ * ℓ)⁻¹)) := by
  obtain ⟨h1, h1'⟩ := p12_unit ℓ
  obtain ⟨h2, h2'⟩ := p12_unit ℓᴴ
  rw [Matrix.conjTranspose_conjTranspose] at h2 h2'
  set W1 := (1 + ℓᴴ * ℓ)⁻¹
  set W2 := (1 + ℓ * ℓᴴ)⁻¹
  have hM : 1 + Complex.I • dilation ℓ =
      Matrix.fromBlocks 1 (Complex.I • ℓᴴ) (Complex.I • ℓ) 1 := by
    rw [p12_dil, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]; simp
  have hMQ : (1 + Complex.I • dilation ℓ) *
      Matrix.fromBlocks W1 ((-Complex.I) • (ℓᴴ * W2)) ((-Complex.I) • (ℓ * W1)) W2 = 1 := by
    rw [hM, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    congr 1
    · rw [one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
      rw [show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I]; ring, one_smul]
      conv_rhs => rw [← h1]
      rw [Matrix.add_mul, Matrix.one_mul]
    · rw [Matrix.one_mul, Matrix.smul_mul, neg_smul, neg_add_cancel]
    · simp [Matrix.mul_smul, Matrix.smul_mul]
    · rw [one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
      rw [show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I]; ring, one_smul]
      conv_rhs => rw [← h2]
      rw [Matrix.add_mul, Matrix.one_mul, add_comm]
  rw [Matrix.inv_eq_right_inv hMQ]
  rw [Matrix.fromBlocks_mul_fromRows]
  simp

lemma p12_fromRows_add {m1 m2 n : Type} (A1 B1 : Matrix m1 n ℂ) (A2 B2 : Matrix m2 n ℂ) :
    Matrix.fromRows A1 A2 + Matrix.fromRows B1 B2 = Matrix.fromRows (A1 + B1) (A2 + B2) := by
  ext (i|i) j <;> simp


lemma p13_one_le {a : Type} [Fintype a] [DecidableEq a] : ‖(1 : Matrix a a ℂ)‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix a a ℂ)
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at h
  have h0 := norm_nonneg (1 : Matrix a a ℂ)
  nlinarith

lemma p13_iso {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] (B : Matrix b a ℂ)
    (hB : Bᴴ * B = 1) : ‖B‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self B
  rw [hB] at h
  have h1 := p13_one_le (a := a)
  have h0 := norm_nonneg B
  nlinarith

lemma p13_N {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (B : Matrix b a ℂ) (N : Matrix a a ℂ) (hN : (1 + Bᴴ * B) * N = 1) : ‖N‖ ≤ 1 := by
  set T : Matrix (Sum a b) a ℂ := Matrix.fromRows N (B * N)
  have hT : Tᴴ * T = Nᴴ := by
    simp only [T, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, ← Matrix.mul_add]
    rw [show N + Bᴴ * B * N = (1 + Bᴴ * B) * N by rw [Matrix.add_mul, Matrix.one_mul],
      hN, Matrix.mul_one]
  have hT2 : ‖T‖ * ‖T‖ = ‖N‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hT, Matrix.l2_opNorm_conjTranspose]
  set P : Matrix a (Sum a b) ℂ := Matrix.fromCols 1 0
  have hP : ‖P‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose]
    apply p13_iso
    simp only [P, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
    simp
  have hPT : P * T = N := by
    simp only [P, T, Matrix.fromCols_mul_fromRows]; simp
  have h1 : ‖N‖ ≤ ‖T‖ := by
    rw [← hPT]
    calc ‖P * T‖ ≤ ‖P‖ * ‖T‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖T‖ := by gcongr
      _ = ‖T‖ := one_mul _
  have h0 := norm_nonneg T
  nlinarith

lemma p13_real (s δ : ℝ) (hs0 : 0 ≤ s) (hss : s^2 = 1 - δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :
    4 * (δ / (1 + s)^2) ≤ 2 * δ := by
  have hs2 : 1/2 ≤ s^2 := by rw [hss]; linarith
  have hs4 : 1/4 ≤ s := by nlinarith
  have : 4 / (1+s)^2 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc 4 * (δ / (1 + s)^2) = δ * (4 / (1+s)^2) := by ring
    _ ≤ δ * 2 := mul_le_mul_of_nonneg_left this hδ
    _ = 2 * δ := by ring

attribute [local instance] Classical.propDecidable Classical.decEq

theorem p13_main {a b e : Type} [Fintype a] [Fintype b] [Fintype e]
    [ia : DecidableEq a] [ib : DecidableEq b] [ie : DecidableEq e]
    (L : Matrix b a ℂ) (α : ℝ) (O : Op e) (Bin : Matrix e a ℂ) (Bout : Matrix e b ℂ)
    (hA : exactAccess L α O Bin Bout) (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :
    spectral (catalyst L α δ O Bin Bout)^2 ≤ 2*δ := by
  obtain rfl : ia = Classical.decEq a := Subsingleton.elim _ _
  obtain rfl : ib = Classical.decEq b := Subsingleton.elim _ _
  obtain rfl : ie = Classical.decEq e := Subsingleton.elim _ _
  obtain ⟨hα, ⟨hO1, hO2⟩, hBin, hBout, hL⟩ := hA
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = Boutᴴ * O * Bin := ⟨_, rfl⟩
  have hα0 : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hLeq : L = (α : ℂ) • ℓ := by
    rw [hℓ, hL, smul_smul, mul_inv_cancel₀ hα0, one_smul]
  subst hLeq
  -- real scalars
  obtain ⟨hnu1, hnu2⟩ := p12_nu δ hδ (by linarith)
  set s := Real.sqrt (1-δ) with hs_def
  set r := Real.sqrt δ with hr_def
  set ν := nu δ with hν_def
  set q := Real.sqrt ν with hq_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s^2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hrr : r^2 = δ := Real.sq_sqrt hδ
  have hν0 : 0 ≤ ν := by rw [hnu1]; positivity
  have hqq : q^2 = ν := Real.sq_sqrt hν0
  have hqs : q * (1 + s) = r := by rw [hnu2]; field_simp
  have hνs : ν * (1 + s) = 1 - s := by
    rw [hnu1]; field_simp; nlinarith
  have hrq : r * q = 1 - s := by
    have : r * q * (1 + s) = (1 - s) * (1 + s) := by rw [← hqs]; nlinarith
    exact mul_right_cancel₀ (by positivity) this
  have cνs : ((1 + s : ℝ) : ℂ) * ν = 1 - s := by push_cast; exact_mod_cast (by linarith [hνs] : (1+s)*ν = 1 - s)
  have cqs : (q : ℂ) * (1 + s) = r := by exact_mod_cast hqs
  have crq : (r : ℂ) * q = 1 - s := by exact_mod_cast hrq
  have cqq : (q : ℂ) * q = ν := by exact_mod_cast (by nlinarith [hqq] : q * q = ν)
  have c1s : (1 + (s : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (1 + s) ≠ 0)
  -- matrices
  set G := ℓᴴ * ℓ with hG
  have hgram : gram ((α : ℂ) • ℓ) α = G := by
    unfold gram
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    have : star (α : ℂ) = α := Complex.conj_ofReal α
    rw [this, show ((α : ℂ) ^ 2)⁻¹ * α * α = 1 by field_simp, one_smul]
  have hdil : (α : ℂ)⁻¹ • dilation ((α : ℂ) • ℓ) = dilation ℓ := by
    unfold dilation
    rw [Matrix.fromBlocks_smul, Matrix.conjTranspose_smul, smul_smul, smul_smul]
    have : star (α : ℂ) = α := Complex.conj_ofReal α
    rw [this, inv_mul_cancel₀ hα0, one_smul, one_smul]; simp
  obtain ⟨hW1, hW2⟩ := p12_unit ℓ
  rw [← hG] at hW1 hW2
  set W := (1 + G)⁻¹ with hW
  have hνG : (ν : ℂ) • G = ((q : ℂ) • ℓ)ᴴ * ((q : ℂ) • ℓ) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [show star (q : ℂ) = q from Complex.conj_ofReal q, cqq]
  obtain ⟨hN1, hN2⟩ := p12_unit ((q : ℂ) • ℓ)
  rw [← hνG] at hN1 hN2
  set N := (1 + (ν : ℂ) • G)⁻¹ with hN
  have hNsum : N + (ν : ℂ) • (ℓᴴ * (ℓ * N)) = 1 := by
    rw [← hN1, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hG, Matrix.mul_assoc]
  have hy : (r : ℂ) • (1 + (s : ℂ) • realCayley G)⁻¹ = (q : ℂ) • ((1 + G) * N) := by
    have h1 : (1 + (s : ℂ) • realCayley G) * (1 + G) = ((1 + s : ℝ) : ℂ) • (1 + (ν : ℂ) • G) := by
      unfold realCayley
      rw [← hW, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, hW2,
        Matrix.mul_one, smul_add, smul_smul, cνs]
      push_cast; module
    have h2 : (1 + (s : ℂ) • realCayley G) * ((((1 + s : ℝ) : ℂ))⁻¹ • ((1 + G) * N)) = 1 := by
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.smul_mul, hN1, smul_smul,
        inv_mul_cancel₀ (by push_cast; exact c1s), one_smul]
    rw [Matrix.inv_eq_right_inv h2, smul_smul, ← cqs]
    push_cast
    rw [mul_assoc, mul_inv_cancel₀ c1s, mul_one]
  have hcat : catalyst ((α : ℂ) • ℓ) α δ O Bin Bout = (1 + Complex.I • oracleLift O) *
      (V0 Bin * ((q : ℂ) • N) + V1 Bout * ((-Complex.I * q) • (ℓ * N))) := by
    unfold catalyst
    dsimp only
    rw [hgram, hdil, hy, p12_inj0, p12_M, Matrix.fromRows_mul, ← hG, ← hW,
      Matrix.mul_assoc, Matrix.fromCols_mul_fromRows]
    congr 3
    · rw [Matrix.mul_smul, ← Matrix.mul_assoc, hW2, Matrix.one_mul]
    · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W, hW2,
        Matrix.one_mul, smul_smul, neg_mul, mul_comm, neg_mul]
  set O' := oracleLift O with hO'
  set V₀ := V0 Bin with hV₀
  set V₁ := V1 Bout with hV₁
  have hV0 : V₀ = Matrix.fromRows Bin (0 : Matrix e a ℂ) := by
    show (inj0 : Matrix (Sum e e) e ℂ) * Bin = _
    rw [p12_inj0, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hV1 : V₁ = Matrix.fromRows (0 : Matrix e b ℂ) Bout := by
    show (inj1 : Matrix (Sum e e) e ℂ) * Bout = _
    rw [p12_inj1, Matrix.fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  have hOl : O' = Matrix.fromBlocks 0 Oᴴ O 0 := rfl
  have hOO : O' * O' = 1 := by
    rw [hOl, Matrix.fromBlocks_multiply]; simp [hO1, hO2]
  have p00 : V₀ᴴ * V₀ = 1 := by
    rw [hV0, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]; simp [hBin]
  have p01 : V₀ᴴ * V₁ = 0 := by
    rw [hV0, hV1, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]; simp
  have p10 : V₁ᴴ * V₀ = 0 := by
    rw [hV0, hV1, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]; simp
  have p11 : V₁ᴴ * V₁ = 1 := by
    rw [hV1, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromRows]; simp [hBout]
  have q00 : V₀ᴴ * (O' * V₀) = 0 := by
    rw [hV0, hOl, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]; simp
  have q01 : V₀ᴴ * (O' * V₁) = ℓᴴ := by
    rw [hV0, hV1, hOl, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]
    simp [hℓ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have q10 : V₁ᴴ * (O' * V₀) = ℓ := by
    rw [hV0, hV1, hOl, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]
    simp [hℓ, Matrix.mul_assoc]
  have q11 : V₁ᴴ * (O' * V₁) = 0 := by
    rw [hV1, hOl, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromBlocks_mul_fromRows, Matrix.fromCols_mul_fromRows]; simp
  have k00 : ∀ X : Matrix a a ℂ, V₀ᴴ * (V₀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, p00, Matrix.one_mul]
  have k01 : ∀ X : Matrix b a ℂ, V₀ᴴ * (V₁ * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, p01, Matrix.zero_mul]
  have k10 : ∀ X : Matrix a a ℂ, V₁ᴴ * (V₀ * X) = 0 := fun X => by
    rw [← Matrix.mul_assoc, p10, Matrix.zero_mul]
  have k11 : ∀ X : Matrix b a ℂ, V₁ᴴ * (V₁ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, p11, Matrix.one_mul]
  have l00 : ∀ X : Matrix a a ℂ, V₀ᴴ * (O' * (V₀ * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc V₀ᴴ, q00, Matrix.zero_mul]
  have l01 : ∀ X : Matrix b a ℂ, V₀ᴴ * (O' * (V₁ * X)) = ℓᴴ * X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc V₀ᴴ, q01]
  have l10 : ∀ X : Matrix a a ℂ, V₁ᴴ * (O' * (V₀ * X)) = ℓ * X := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc V₁ᴴ, q10]
  have l11 : ∀ X : Matrix b a ℂ, V₁ᴴ * (O' * (V₁ * X)) = 0 := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc V₁ᴴ, q11, Matrix.zero_mul]
  have kOO : ∀ X : Matrix (Sum e e) a ℂ, O' * (O' * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hOO, Matrix.one_mul]
  rw [hcat]
  obtain ⟨w, hw⟩ : ∃ w, w = V₀ * ((q : ℂ) • N) + V₁ * ((-Complex.I * q) • (ℓ * N)) := ⟨_, rfl⟩
  rw [← hw]
  have hO'h : O'ᴴ = O' := by
    rw [hOl, Matrix.fromBlocks_conjTranspose]; simp
  have hc : ((1 + Complex.I • O') * w)ᴴ * ((1 + Complex.I • O') * w) = (2 : ℂ) • (wᴴ * w) := by
    rw [Matrix.conjTranspose_mul, show (1 + Complex.I • O')ᴴ = 1 + star Complex.I • O' by
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hO'h, Matrix.conjTranspose_one]]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, kOO, smul_add]
    rw [show star Complex.I = -Complex.I from Complex.conj_I]
    match_scalars <;> first | linear_combination -Complex.I_sq | linear_combination -2*Complex.I_sq | ring
  have hww : wᴴ * w = ((q : ℂ) • N)ᴴ * ((q : ℂ) • N) +
      ((-Complex.I * q) • (ℓ * N))ᴴ * ((-Complex.I * q) • (ℓ * N)) := by
    rw [hw]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_assoc, k00, k01, k10, k11, Matrix.mul_zero, add_zero, zero_add]
  have hℓn : ‖ℓ‖ ≤ 1 := by
    rw [hℓ]
    have h1 : ‖Boutᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact p13_iso _ hBout
    have h2 : ‖O‖ ≤ 1 := p13_iso _ hO1
    have h3 : ‖Bin‖ ≤ 1 := p13_iso _ hBin
    calc ‖Boutᴴ * O * Bin‖ ≤ ‖Boutᴴ * O‖ * ‖Bin‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Boutᴴ‖ * ‖O‖) * ‖Bin‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * 1) * 1 := by gcongr
      _ = 1 := by norm_num
  have hNn : ‖N‖ ≤ 1 := p13_N ((q : ℂ) • ℓ) N (by rw [← hνG]; exact hN1)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hz1 : ‖(q : ℂ) • N‖ ≤ q := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hq0]
    calc q * ‖N‖ ≤ q * 1 := mul_le_mul_of_nonneg_left hNn hq0
      _ = q := mul_one q
  have hz2 : ‖(-Complex.I * q) • (ℓ * N)‖ ≤ q := by
    rw [norm_smul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hq0, one_mul]
    have : ‖ℓ * N‖ ≤ 1 := by
      calc ‖ℓ * N‖ ≤ ‖ℓ‖ * ‖N‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * 1 := by gcongr
        _ = 1 := by norm_num
    calc q * ‖ℓ * N‖ ≤ q * 1 := mul_le_mul_of_nonneg_left this hq0
      _ = q := mul_one q
  unfold spectral
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hc, two_smul]
  have hsum := norm_add_le (((q : ℂ) • N)ᴴ * ((q : ℂ) • N))
      (((-Complex.I * q) • (ℓ * N))ᴴ * ((-Complex.I * q) • (ℓ * N)))
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.l2_opNorm_conjTranspose_mul_self] at hsum
  refine (norm_add_le _ _).trans ?_
  have hz1' := norm_nonneg ((q : ℂ) • N)
  have hz2' := norm_nonneg ((-Complex.I * q) • (ℓ * N))
  have hb : ‖(q : ℂ) • N‖ * ‖(q : ℂ) • N‖ + ‖(-Complex.I * q) • (ℓ * N)‖ *
      ‖(-Complex.I * q) • (ℓ * N)‖ ≤ 2 * ν := by
    have e1 := mul_le_mul hz1 hz1 hz1' hq0
    have e2 := mul_le_mul hz2 hz2 hz2' hq0
    have e3 : q * q = ν := by rw [← hqq]; ring
    linarith
  have hδν : 4 * ν ≤ 2 * δ := by
    rw [hnu1]; exact p13_real s δ hs0 hss hδ hδ'
  have hfin : ‖wᴴ * w‖ ≤ 2 * ν := by rw [hww]; exact hsum.trans hb
  linarith

theorem solution (n a : ℕ) (L : Op (Bits n)) (α : ℝ) (O : Op (Bits a))
      (ha : n ≤ a) (hA : exactAccess L α O (padding n a) (padding n a)) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) :
    spectral (catalyst L α δ O (padding n a) (padding n a))^2 ≤ 2*δ :=
  p13_main L α O (padding n a) (padding n a) hA δ hδ hδ'
