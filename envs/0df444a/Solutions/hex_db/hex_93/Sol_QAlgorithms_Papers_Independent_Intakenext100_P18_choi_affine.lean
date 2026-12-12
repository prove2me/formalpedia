-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P18.choi_affine
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-12T02:13:20.661466+00:00
-- url     : https://prove2.me/submissions/24b82fad-32ae-45f3-a2f8-8c719942f965

import Definitions.hex_44.hex_b8.Def_QAlgorithms_Papers_Independent_Intakenext100_P18
noncomputable section

open QAlgorithms MeasureTheory

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QAlgorithms.Papers.Independent.Intakenext100.P18

open QAlgorithms.Papers.Independent.Claimed50.P28 (maximallyEntangledDensity)

open QAlgorithms.Papers.Independent.Support50.P11 (choiState teleportWeyl bellKet)

open QAlgorithms.Papers.Independent.Renew46.P40 (initialJoint)


end QAlgorithms.Papers.Independent.Intakenext100.P18

open QAlgorithms.Papers.Independent.Claimed50.P28 (maximallyEntangledDensity)

open QAlgorithms.Papers.Independent.Support50.P11 (choiState teleportWeyl bellKet)

open QAlgorithms.Papers.Independent.Renew46.P40 (initialJoint)

open QAlgorithms.Papers.Independent.Intakenext100.P18

/-- PDF pp.3--4, (2)--(9): the actual normalized Choi map is an affine
bijection with the displayed computed inverse. The first marginal is I/d.
No claim of physical channel recovery by teleportation is part of this result. -/
theorem solution (d : ℕ) (hd : 0 < d) :
    (∀ E : Superop (Fin d) (Fin d), IsChannel E →
      IsDensityMatrix (choiState E) ∧
      traceRight (choiState E) = ((1 / (d : ℝ) : ℝ) : ℂ) • 1 ∧
      choiInverse d (choiState E) = E) ∧
    (∀ rho : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      IsDensityMatrix rho → traceRight rho = ((1 / (d : ℝ) : ℝ) : ℂ) • 1 →
      IsChannel (choiInverse d rho) ∧ choiState (choiInverse d rho) = rho) ∧
    (∀ E G : Superop (Fin d) (Fin d), IsChannel E → IsChannel G →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      choiState (fun X => (t : ℂ) • E X + ((1 - t : ℝ) : ℂ) • G X) =
        (t : ℂ) • choiState E + ((1 - t : ℝ) : ℂ) • choiState G) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hscalar : (((1 / (d : ℝ)) : ℝ) : ℂ) = (d : ℂ)⁻¹ := by
    push_cast
    rw [one_div]
  have hscalar_nn : (0 : ℂ) ≤ (d : ℂ)⁻¹ := by
    have h1 : (d : ℂ)⁻¹ = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.le_def]
    constructor <;> simp
  have hkentry : ∀ (n : ℕ) (K : Fin n → Matrix (Fin d) (Fin d) ℂ)
      (X : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d),
      (∑ ℓ, K ℓ * X * (K ℓ)ᴴ) a b =
        ∑ ℓ, ∑ i, ∑ j, K ℓ a i * X i j * conj (K ℓ b j) := by
    intro n K X a b
    rw [Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro ℓ _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hktrace : ∀ (n : ℕ) (K : Fin n → Matrix (Fin d) (Fin d) ℂ),
      (∑ ℓ, (K ℓ)ᴴ * K ℓ = 1) → ∀ X : Matrix (Fin d) (Fin d) ℂ,
      (∑ ℓ, K ℓ * X * (K ℓ)ᴴ).trace = X.trace := by
    intro n K hK X
    have h1 : ∀ ℓ : Fin n, (K ℓ * X * (K ℓ)ᴴ).trace = ((K ℓ)ᴴ * K ℓ * X).trace := by
      intro ℓ
      rw [Matrix.trace_mul_cycle]
    rw [Matrix.trace_sum]
    simp_rw [h1]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]
  have hsingle_trace : ∀ i j : Fin d,
      (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; simp [Matrix.trace, Matrix.single]
    · simp [Matrix.trace, Matrix.single, h, Ne.symm h]
  have hsingle_sum : ∀ (f : Fin d → Fin d → ℂ) (i j : Fin d),
      (∑ p, ∑ q, Matrix.single i j (1 : ℂ) p q * f p q) = f i j := by
    intro f i j
    simp only [Matrix.single_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      simp [Ne.symm hx]
    · simp
  have hchoiState_entry : ∀ (E : Superop (Fin d) (Fin d)) (p q : Fin d × Fin d),
      choiState E p q = (d : ℂ)⁻¹ * E (Matrix.single p.1 q.1 (1 : ℂ)) p.2 q.2 := by
    intro E p q
    simp only [choiState, _root_.QAlgorithms.Papers.Independent.Information100.P34.choi,
      Fintype.card_fin, Matrix.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro E hEch
    obtain ⟨m, K, hK, hEeq⟩ := hEch
    have hsumK : ∑ ℓ, (K ℓ)ᴴ * K ℓ = 1 := hK
    have hentry : ∀ X a b, E X a b =
        ∑ ℓ, ∑ i, ∑ j, K ℓ a i * X i j * conj (K ℓ b j) := by
      intro X a b
      rw [hEeq]
      exact hkentry m K X a b
    have hentry_single : ∀ i j a b, E (Matrix.single i j (1 : ℂ)) a b =
        ∑ ℓ, K ℓ a i * conj (K ℓ b j) := by
      intro i j a b
      rw [hentry]
      apply Finset.sum_congr rfl
      intro ℓ _
      have hterm : (∑ p, ∑ q, K ℓ a p * Matrix.single i j (1 : ℂ) p q * conj (K ℓ b q)) =
          ∑ p, ∑ q, Matrix.single i j (1 : ℂ) p q * (K ℓ a p * conj (K ℓ b q)) := by
        apply Finset.sum_congr rfl; intro p _
        apply Finset.sum_congr rfl; intro q _
        ring
      rw [hterm, hsingle_sum]
    have htraceE : ∀ X, (E X).trace = X.trace := by
      intro X
      rw [hEeq]
      exact hktrace m K hsumK X
    have hpsd : (choiState E).PosSemidef := by
      set V : Matrix (Fin d × Fin d) (Fin m) ℂ :=
        Matrix.of fun p ℓ => K ℓ p.2 p.1 with hV
      have hfactor : _root_.QAlgorithms.Papers.Independent.Information100.P34.choi E =
          V * Vᴴ := by
        ext ⟨i, a⟩ ⟨j, b⟩
        show E (Matrix.single i j (1 : ℂ)) a b = (V * Vᴴ) (i, a) (j, b)
        rw [hentry_single]
        simp [hV, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hgram : (V * Vᴴ).PosSemidef := by
        have h := Matrix.posSemidef_conjTranspose_mul_self Vᴴ
        simpa using h
      have hpsdchoi : (_root_.QAlgorithms.Papers.Independent.Information100.P34.choi E).PosSemidef := by
        rwa [hfactor]
      show (((Fintype.card (Fin d) : ℂ)⁻¹) •
        _root_.QAlgorithms.Papers.Independent.Information100.P34.choi E).PosSemidef
      rw [Fintype.card_fin]
      exact hpsdchoi.smul hscalar_nn
    have htrace1 : (choiState E).trace = 1 := by
      have hdiag : ∀ i : Fin d, ∑ a, choiState E (i, a) (i, a) = (d : ℂ)⁻¹ := by
        intro i
        have h1 : (∑ a, choiState E (i, a) (i, a)) =
            (d : ℂ)⁻¹ * (E (Matrix.single i i (1 : ℂ))).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [hchoiState_entry]
        rw [h1, htraceE, hsingle_trace]
        simp
      show (∑ p, choiState E p p) = 1
      rw [Fintype.sum_prod_type]
      simp_rw [hdiag]
      simp [Finset.sum_const, Fintype.card_fin, hdC]
    have htrRight : traceRight (choiState E) = (((1 / (d : ℝ)) : ℝ) : ℂ) • 1 := by
      ext j k
      show (∑ h, choiState E (j, h) (k, h)) = _
      have h1 : (∑ h, choiState E (j, h) (k, h)) =
          (d : ℂ)⁻¹ * (E (Matrix.single j k (1 : ℂ))).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        rw [hchoiState_entry]
      rw [h1, htraceE, hsingle_trace, hscalar]
      by_cases hjk : j = k <;> simp [hjk, Matrix.smul_apply, smul_eq_mul]
    have hinv : choiInverse d (choiState E) = E := by
      funext X
      ext a b
      show (d : ℂ) * ∑ i, ∑ j, X i j * choiState E (i, a) (j, b) = E X a b
      have hL : (d : ℂ) * (∑ i, ∑ j, X i j * choiState E (i, a) (j, b)) =
          ∑ i, ∑ j, X i j * (∑ ℓ, K ℓ a i * conj (K ℓ b j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        show (d : ℂ) * (X i j * choiState E (i, a) (j, b)) =
          X i j * ∑ ℓ, K ℓ a i * conj (K ℓ b j)
        rw [hchoiState_entry, hentry_single]
        rw [show (d : ℂ) * (X i j * ((d : ℂ)⁻¹ * ∑ ℓ, K ℓ a i * conj (K ℓ b j))) =
            ((d : ℂ) * (d : ℂ)⁻¹) * (X i j * ∑ ℓ, K ℓ a i * conj (K ℓ b j)) from by ring,
          mul_inv_cancel₀ hdC, one_mul]
      rw [hL, hentry]
      simp_rw [Finset.mul_sum]
      trans (∑ i, ∑ ℓ, ∑ j, X i j * (K ℓ a i * conj (K ℓ b j)))
      · apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      · trans (∑ ℓ, ∑ i, ∑ j, X i j * (K ℓ a i * conj (K ℓ b j)))
        · exact Finset.sum_comm
        · apply Finset.sum_congr rfl; intro ℓ _
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          ring
    exact ⟨⟨hpsd, htrace1⟩, htrRight, hinv⟩
  · intro rho hrho htr
    obtain ⟨hrpsd, -⟩ := hrho
    obtain ⟨V, hV⟩ : ∃ V : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, V * Vᴴ = rho := by
      set h := hrpsd.isHermitian with hh
      set U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ := ↑h.eigenvectorUnitary with hU
      set Dsqrt : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
        Matrix.diagonal (fun i => ((Real.sqrt (h.eigenvalues i) : ℝ) : ℂ)) with hD
      refine ⟨U * Dsqrt, ?_⟩
      have hnn : ∀ i, 0 ≤ h.eigenvalues i := fun i => hrpsd.eigenvalues_nonneg i
      have hD2 : Dsqrt * Dsqrtᴴ =
          Matrix.diagonal (fun i => ((h.eigenvalues i : ℝ) : ℂ)) := by
        rw [hD, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hnn i)]
      have hspec' : rho = U * Matrix.diagonal (fun i => ((h.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
        nth_rewrite 1 [h.spectral_theorem]
        simp [hU, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose]
      calc (U * Dsqrt) * (U * Dsqrt)ᴴ
          = U * (Dsqrt * Dsqrtᴴ) * Uᴴ := by
            simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => ((h.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by rw [hD2]
        _ = rho := hspec'.symm
    set e : Fin (d * d) ≃ Fin d × Fin d := finProdFinEquiv.symm with hedef
    set s : ℂ := ((Real.sqrt (d : ℝ) : ℝ) : ℂ) with hsdef
    have hsconj : conj s = s := by simp [hsdef]
    have hss : s * s = (d : ℂ) := by
      rw [hsdef, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (d : ℝ))]
      norm_cast
    have hsumV : ∀ x y : Fin d × Fin d,
        (∑ c, V x (e c) * conj (V y (e c))) = rho x y := by
      intro x y
      have h1 : (∑ c, V x (e c) * conj (V y (e c))) =
          ∑ p, V x p * conj (V y p) :=
        Equiv.sum_comp e (fun p => V x p * conj (V y p))
      rw [h1, ← hV]
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hsumVconj : ∀ x y : Fin d × Fin d,
        (∑ c, conj (V x (e c)) * V y (e c)) = rho y x := by
      intro x y
      have h1 : (∑ c, conj (V x (e c)) * V y (e c)) =
          conj (∑ c, V x (e c) * conj (V y (e c))) := by
        simp [map_sum, map_mul]
      rw [h1, hsumV]
      have hherm : rhoᴴ = rho := hrpsd.isHermitian
      have hentry := congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ => M y x) hherm
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using hentry
    refine ⟨⟨d * d, fun c => Matrix.of fun a i => s * V (i, a) (e c), ?_, ?_⟩, ?_⟩
    · simp only [IsKrausFamily]
      ext i j
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, Matrix.of_apply]
      have hterm : ∀ c a, conj (s * V (i, a) (e c)) * (s * V (j, a) (e c)) =
          (d : ℂ) * (conj (V (i, a) (e c)) * V (j, a) (e c)) := by
        intro c a
        rw [map_mul, hsconj, ← hss]
        ring
      simp_rw [hterm]
      trans (∑ a, ∑ c, (d : ℂ) * (conj (V (i, a) (e c)) * V (j, a) (e c)))
      · exact Finset.sum_comm
      · trans ((d : ℂ) * ∑ a, ∑ c, conj (V (i, a) (e c)) * V (j, a) (e c))
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.mul_sum]
        · rw [show (∑ a, ∑ c, conj (V (i, a) (e c)) * V (j, a) (e c)) =
              ∑ a, rho (j, a) (i, a) from
            Finset.sum_congr rfl fun a _ => hsumVconj (i, a) (j, a)]
          have htrj : (∑ a, rho (j, a) (i, a)) =
              (((1 / (d : ℝ)) : ℝ) : ℂ) * (if j = i then 1 else 0) := by
            have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M j i) htr
            simpa [traceRight, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
          rw [htrj, hscalar]
          by_cases hij : i = j
          · subst hij; simp [hdC]
          · simp [hij, Ne.symm hij]
    · intro X
      ext a b
      show (d : ℂ) * ∑ i, ∑ j, X i j * rho (i, a) (j, b) =
        krausApply (fun c => Matrix.of fun a i => s * V (i, a) (e c)) X a b
      simp only [krausApply]
      rw [hkentry]
      simp only [Matrix.of_apply]
      have hterm : ∀ c i j, (s * V (i, a) (e c)) * X i j * conj (s * V (j, b) (e c)) =
          (d : ℂ) * (X i j * (V (i, a) (e c) * conj (V (j, b) (e c)))) := by
        intro c i j
        rw [map_mul, hsconj, ← hss]
        ring
      simp_rw [hterm]
      trans ((d : ℂ) * ∑ c, ∑ i, ∑ j, X i j * (V (i, a) (e c) * conj (V (j, b) (e c))))
      · congr 1
        trans (∑ i, ∑ j, ∑ c, X i j * (V (i, a) (e c) * conj (V (j, b) (e c))))
        · apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [← hsumV (i, a) (j, b), Finset.mul_sum]
        · trans (∑ i, ∑ c, ∑ j, X i j * (V (i, a) (e c) * conj (V (j, b) (e c))))
          · apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
          · exact Finset.sum_comm
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
    · ext ⟨i, a⟩ ⟨j, b⟩
      show choiState (choiInverse d rho) (i, a) (j, b) = rho (i, a) (j, b)
      rw [hchoiState_entry]
      have hinv_entry : choiInverse d rho (Matrix.single i j (1 : ℂ)) a b =
          (d : ℂ) * rho (i, a) (j, b) := by
        show (d : ℂ) * ∑ p, ∑ q, Matrix.single i j (1 : ℂ) p q * rho (p, a) (q, b) = _
        rw [hsingle_sum]
      show (d : ℂ)⁻¹ * choiInverse d rho (Matrix.single i j (1 : ℂ)) a b = rho (i, a) (j, b)
      rw [hinv_entry, ← mul_assoc, inv_mul_cancel₀ hdC, one_mul]
  · intro E G _ _ t _ _
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [hchoiState_entry, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

end
