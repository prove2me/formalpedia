-- Prove2me | solution 1 for NLTMGauged.fact_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:04:09.482936+00:00
-- url     : https://prove2.me/submissions/5ff57e13-cc9a-4fa0-b3f2-997b47c920a6

import Mathlib
import Definitions.hex_4f.hex_67.Def_NLTMGauged_Qudit

open Matrix Polynomial

namespace NLTMGauged.AuxF1

theorem log_ratio_ge (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    2 * y ≤ Real.log (1 + y) - Real.log (1 - y) := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := y) (by rw [abs_of_nonneg hy0]; exact hy1)
  have := le_hasSum h 0 (fun j _ => by positivity)
  simpa using this

theorem cheb_closed (x0 ρ : ℝ) (hρ : ρ ≠ 0) (hx : ρ + ρ⁻¹ = 2 * x0) :
    ∀ n : ℕ, (Chebyshev.T ℝ (n : ℤ)).eval x0 = (ρ ^ n + ρ⁻¹ ^ n) / 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Chebyshev.T_zero]
    | 1 =>
      simp only [Nat.cast_one, Chebyshev.T_one, eval_X, pow_one]
      linarith
    | k + 2 =>
      have e : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
      rw [e, Chebyshev.T_add_two]
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      have e1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [e1] at h1
      simp only [eval_sub, eval_mul, eval_X, eval_ofNat, h1, h0]
      rw [show (2 : ℝ) * x0 = ρ + ρ⁻¹ by linarith]
      have hσ : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ hρ
      generalize ρ⁻¹ = σ at hσ ⊢
      linear_combination ((σ ^ k + ρ ^ k) / 2) * hσ

theorem cheb_le_one (n : ℕ) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
    |(Chebyshev.T ℝ (n : ℤ)).eval y| ≤ 1 := by
  have hc : Real.cos (Real.arccos y) = y := Real.cos_arccos hy.1 hy.2
  rw [← hc, Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- The scalar Chebyshev filter. -/
theorem cheb_exists (s : ℕ) (a : ℝ) (ha0 : 0 < a) (ha : a < 1 / 2) :
    ∃ f : ℝ[X], f.natDegree ≤ ⌈Real.sqrt s / 2 * Real.log (2 / a)⌉₊ ∧ f.eval 0 = 1 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ s → |f.eval (k : ℝ)| ≤ a := by
  set D := ⌈Real.sqrt s / 2 * Real.log (2 / a)⌉₊ with hD
  have hlog : 0 < Real.log (2 / a) := Real.log_pos (by rw [lt_div_iff₀ ha0]; linarith)
  rcases Nat.lt_or_ge s 2 with hs | hs
  · interval_cases s
    · refine ⟨1, by simp, by simp, fun k hk hks => by omega⟩
    · refine ⟨1 - X, ?_, by simp, fun k hk hks => ?_⟩
      · have hD1 : 1 ≤ D := by
          rw [hD, Nat.one_le_ceil_iff]
          simp only [Nat.cast_one, Real.sqrt_one]
          positivity
        calc (1 - X : ℝ[X]).natDegree ≤ 1 := by
              apply (natDegree_sub_le _ _).trans
              simp
          _ ≤ D := hD1
      · have : k = 1 := by omega
        subst this
        simp; linarith
  · have hs1 : (1 : ℝ) < s := by exact_mod_cast hs
    have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by linarith)
    have hsq2 : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt (by linarith)
    have hsq1 : 1 < Real.sqrt s := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) hs1
    set x0 : ℝ := ((s : ℝ) + 1) / ((s : ℝ) - 1) with hx0
    set ρ : ℝ := (Real.sqrt s + 1) / (Real.sqrt s - 1) with hρ
    have hρpos : 0 < ρ := div_pos (by linarith) (by linarith)
    have hρx : ρ + ρ⁻¹ = 2 * x0 := by
      rw [hρ, hx0, inv_div]
      have h1 : Real.sqrt s - 1 ≠ 0 := by linarith
      have h2 : Real.sqrt s + 1 ≠ 0 := by linarith
      have h3 : (s : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      nlinarith [hsq2]
    have hT := cheb_closed x0 ρ hρpos.ne' hρx
    set c := (Chebyshev.T ℝ (D : ℤ)).eval x0 with hc
    -- `ρ^D ≥ 2/a`
    have hlogρ : 2 / Real.sqrt s ≤ Real.log ρ := by
      have hy0 : (0 : ℝ) ≤ 1 / Real.sqrt s := by positivity
      have hy1 : 1 / Real.sqrt s < 1 := by rw [div_lt_one hsq]; exact hsq1
      have h := log_ratio_ge (1 / Real.sqrt s) hy0 hy1
      have hρ' : ρ = (1 + 1 / Real.sqrt s) / (1 - 1 / Real.sqrt s) := by
        rw [hρ]
        field_simp
      rw [hρ', Real.log_div (by positivity) (by linarith)]
      calc 2 / Real.sqrt s = 2 * (1 / Real.sqrt s) := by ring
        _ ≤ _ := h
    have hDge : Real.sqrt s / 2 * Real.log (2 / a) ≤ D := Nat.le_ceil _
    have hDlog : Real.log (2 / a) ≤ D * Real.log ρ := by
      have h1 : Real.log (2 / a) = Real.sqrt s / 2 * Real.log (2 / a) * (2 / Real.sqrt s) := by
        field_simp
      rw [h1]
      apply mul_le_mul hDge hlogρ (by positivity) (by positivity)
    have hρD : 2 / a ≤ ρ ^ D := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hρpos]
      calc 2 / a = Real.exp (Real.log (2 / a)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log ρ * D) := Real.exp_le_exp.mpr (by linarith)
    have hcge : 1 / a ≤ c := by
      rw [hc, hT D]
      have : 0 ≤ ρ⁻¹ ^ D := by positivity
      have h2 : 1 / a = (2 / a) / 2 := by ring
      rw [h2]
      linarith
    have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hcge
    refine ⟨C (1 / c) * (Chebyshev.T ℝ (D : ℤ)).comp (C x0 - C (2 / ((s : ℝ) - 1)) * X), ?_, ?_, ?_⟩
    · calc _ ≤ ((Chebyshev.T ℝ (D : ℤ)).comp (C x0 - C (2 / ((s : ℝ) - 1)) * X)).natDegree :=
            natDegree_C_mul_le _ _
        _ ≤ (Chebyshev.T ℝ (D : ℤ)).natDegree * (C x0 - C (2 / ((s : ℝ) - 1)) * X).natDegree :=
            natDegree_comp_le
        _ ≤ D * 1 := by
            apply Nat.mul_le_mul
            · rw [Chebyshev.natDegree_T]; simp
            · apply (natDegree_sub_le _ _).trans
              simp only [natDegree_C, zero_le, max_le_iff, true_and]
              exact (natDegree_C_mul_le _ _).trans natDegree_X_le
        _ = D := mul_one D
    · simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X, mul_zero, sub_zero]
      rw [← hc]
      field_simp
    · intro k hk hks
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hks' : (k : ℝ) ≤ s := by exact_mod_cast hks
      simp only [eval_mul, eval_C, eval_comp, eval_sub, eval_X]
      have hL : x0 - 2 / ((s : ℝ) - 1) * k ∈ Set.Icc (-1 : ℝ) 1 := by
        have h3 : (0 : ℝ) < (s : ℝ) - 1 := by linarith
        have he : x0 - 2 / ((s : ℝ) - 1) * k = ((s : ℝ) + 1 - 2 * k) / ((s : ℝ) - 1) := by
          rw [hx0]
          field_simp
        rw [he]
        constructor
        · rw [le_div_iff₀ h3]
          linarith
        · rw [div_le_iff₀ h3]
          linarith
      have h1 := cheb_le_one D _ hL
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / c)]
      calc 1 / c * |(Chebyshev.T ℝ (D : ℤ)).eval (x0 - 2 / ((s : ℝ) - 1) * k)| ≤ 1 / c * 1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ a := by
            rw [mul_one, div_le_iff₀ hcpos]
            rw [div_le_iff₀ ha0] at hcge
            linarith

/-- `p_n = ∏_{k ≤ n} (X − k)`. -/
noncomputable def pN (n : ℕ) : ℝ[X] := ∏ k ∈ Finset.range (n + 1), (X - C (k : ℝ))

theorem pN_succ (n : ℕ) : pN (n + 1) = pN n * (X - C ((n + 1 : ℕ) : ℝ)) := by
  unfold pN
  rw [Finset.prod_range_succ]

theorem pN_comp (n : ℕ) : (pN (n + 1)).comp (X + C 1) = pN n * (X + C 1) := by
  unfold pN
  rw [Polynomial.prod_comp, Finset.prod_range_succ']
  simp only [sub_comp, X_comp, C_comp, Nat.cast_zero, map_zero, sub_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  push_cast
  rw [map_add, map_one]
  ring

section Mat

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem aeval_add_proj (A Q : Matrix ι ι ℂ) (hQ : Q * Q = Q) (hc : A * Q = Q * A) (g : ℝ[X]) :
    aeval (Q + A) g = aeval (A + 1) g * Q + aeval A g * (1 - Q) := by
  have hpow : ∀ n : ℕ, (Q + A) ^ n = (A + 1) ^ n * Q + A ^ n * (1 - Q) := by
    intro n
    have hcomm : Commute A Q := hc
    induction n with
    | zero => simp
    | succ n ih =>
      have c1 : Commute Q ((A + 1) ^ n) := ((hcomm.symm.add_right (Commute.one_right Q)).pow_right n)
      have c2 : Commute Q (A ^ n) := hcomm.symm.pow_right n
      rw [pow_succ', ih, pow_succ', pow_succ']
      have e1 : Q * ((A + 1) ^ n * Q) = (A + 1) ^ n * Q := by
        rw [← mul_assoc, c1.eq, mul_assoc, hQ]
      have e2 : Q * (A ^ n * (1 - Q)) = 0 := by
        rw [← mul_assoc, c2.eq, mul_assoc, mul_sub, mul_one, hQ, sub_self, mul_zero]
      calc (Q + A) * ((A + 1) ^ n * Q + A ^ n * (1 - Q))
          = Q * ((A + 1) ^ n * Q) + Q * (A ^ n * (1 - Q)) + A * ((A + 1) ^ n * Q) +
              A * (A ^ n * (1 - Q)) := by noncomm_ring
        _ = (A + 1) * (A + 1) ^ n * Q + A * A ^ n * (1 - Q) := by
            rw [e1, e2]; noncomm_ring
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, hp, hq]
    noncomm_ring
  | monomial n c =>
    simp only [aeval_monomial]
    rw [hpow n]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_add, mul_add,
      Matrix.mul_smul, smul_mul_assoc]

theorem annihilate {s : ℕ} (Pr : Fin s → Matrix ι ι ℂ) (hPr : ∀ j, Pr j * Pr j = Pr j)
    (hcomm : ∀ j j', Pr j * Pr j' = Pr j' * Pr j) :
    ∀ T : Finset (Fin s), aeval (∑ j ∈ T, (1 - Pr j)) (pN T.card) = 0 := by
  intro T
  induction T using Finset.induction_on with
  | empty => simp [pN]
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    set A := ∑ j ∈ T, (1 - Pr j) with hA
    set Q := 1 - Pr i with hQdef
    have hQ : Q * Q = Q := by
      rw [hQdef, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hPr]
      abel
    have hc : A * Q = Q * A := by
      rw [hA, hQdef, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [sub_mul, mul_sub, one_mul, mul_one]
      rw [hcomm j i]
      abel
    rw [aeval_add_proj A Q hQ hc]
    have h1 : aeval A (pN (T.card + 1)) = 0 := by
      rw [pN_succ, map_mul, ih, zero_mul]
    have h2 : aeval (A + 1) (pN (T.card + 1)) = 0 := by
      have : aeval (A + 1) (pN (T.card + 1)) = aeval A ((pN (T.card + 1)).comp (X + C 1)) := by
        rw [aeval_comp]
        simp
      rw [this, pN_comp, map_mul, ih, zero_mul]
    rw [h1, h2, zero_mul, zero_mul, add_zero]

theorem aeval_eigen (H : Matrix ι ι ℂ) (v : ι → ℂ) (lam : ℝ) (hv : H *ᵥ v = (lam : ℂ) • v)
    (g : ℝ[X]) : aeval H g *ᵥ v = ((g.eval lam : ℝ) : ℂ) • v := by
  have hpow : ∀ n : ℕ, H ^ n *ᵥ v = ((lam ^ n : ℝ) : ℂ) • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul]
      push_cast
      ring_nf
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, eval_add]
    push_cast
    rw [add_smul]
  | monomial n c =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hpow n]
    rw [show (c • (((lam ^ n : ℝ) : ℂ) • v)) = ((c : ℂ) * ((lam ^ n : ℝ) : ℂ)) • v by
      rw [← smul_smul]; rfl]
    push_cast
    rfl

end Mat

theorem span_mem {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ} (Pr : Fin s → Matrix ι ι ℂ)
    (D : ℕ) (f : ℝ[X]) (hf : f.natDegree ≤ D) :
    aeval (∑ j, (1 - Pr j)) f ∈
      Submodule.span ℂ {X | ∃ l : List (Fin s), l.length ≤ D ∧ X = (l.map Pr).prod} := by
  set 𝒮 : ℕ → Submodule ℂ (Matrix ι ι ℂ) := fun k =>
    Submodule.span ℂ {X | ∃ l : List (Fin s), l.length ≤ k ∧ X = (l.map Pr).prod} with h𝒮
  have mono : ∀ k k', k ≤ k' → 𝒮 k ≤ 𝒮 k' := fun k k' h =>
    Submodule.span_mono (fun X ⟨l, hl, hX⟩ => ⟨l, hl.trans h, hX⟩)
  have hstep : ∀ k, ∀ Y ∈ 𝒮 k, (∑ j, (1 - Pr j)) * Y ∈ 𝒮 (k + 1) := by
    intro k Y hY
    induction hY using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      rw [Finset.sum_mul]
      apply Submodule.sum_mem
      intro j _
      rw [sub_mul, one_mul]
      apply Submodule.sub_mem
      · exact mono k (k + 1) (by omega) (Submodule.subset_span ⟨l, hl, rfl⟩)
      · apply Submodule.subset_span
        refine ⟨j :: l, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · simp
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c hx
  have hpow : ∀ n, (∑ j, (1 - Pr j)) ^ n ∈ 𝒮 n := by
    intro n
    induction n with
    | zero => exact Submodule.subset_span ⟨[], by simp, by simp⟩
    | succ n ih => rw [pow_succ']; exact hstep n _ ih
  rw [aeval_eq_sum_range]
  apply Submodule.sum_mem
  intro i hi
  have hi' : i ≤ D := by have := Finset.mem_range.mp hi; omega
  rw [← Complex.coe_smul]
  exact Submodule.smul_mem _ _ (mono i D hi' (hpow i))

theorem opNorm_bound {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ)
    (hH : H.IsHermitian) (s : ℕ) (hann : aeval H (pN s) = 0) (f : ℝ[X]) (h0 : f.eval 0 = 1)
    (a : ℝ) (ha : 0 ≤ a) (hk : ∀ k : ℕ, 1 ≤ k → k ≤ s → |f.eval (k : ℝ)| ≤ a) :
    NLTMGauged.opNorm (aeval H f - NLTMGauged.projOnto (NLTMGauged.matKer H)) ≤ a := by
  classical
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) with hT
  set L : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ι :=
    (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap with hL
  set K : Submodule ℂ (EuclideanSpace ℂ ι) := (NLTMGauged.matKer H).map L with hK
  set q := K.starProjection with hq
  have hproj : T (NLTMGauged.projOnto (NLTMGauged.matKer H)) = q := by
    simp only [NLTMGauged.projOnto]
    exact StarAlgEquiv.apply_symm_apply _ _
  set h := T H with hh
  have hhstar : star h = h := by
    rw [hh, ← map_star, Matrix.star_eq_conjTranspose, hH.eq]
  have hhsym : ∀ x y, inner ℂ (h x) y = inner ℂ x (h y) :=
    (show IsSelfAdjoint h from hhstar).isSymmetric
  set b := hH.eigenvectorBasis with hb
  set lam := hH.eigenvalues with hlam
  have hbH : ∀ j, H *ᵥ (b j).ofLp = (lam j : ℂ) • (b j).ofLp := by
    intro j
    have := hH.mulVec_eigenvectorBasis j
    rw [this]
    ext i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rfl
  have hhb : ∀ j, h (b j) = (lam j : ℂ) • b j := by
    intro j
    apply (WithLp.linearEquiv 2 ℂ (ι → ℂ)).injective
    show (h (b j)).ofLp = ((lam j : ℂ) • b j).ofLp
    rw [hh, Matrix.ofLp_toEuclideanCLM, hbH j, WithLp.ofLp_smul]
  have hbne : ∀ j, (b j).ofLp ≠ 0 := by
    intro j h0'
    have : b j = 0 := by
      apply (WithLp.linearEquiv 2 ℂ (ι → ℂ)).injective
      show (b j).ofLp = (0 : EuclideanSpace ℂ ι).ofLp
      rw [h0']; rfl
    have hn := b.orthonormal.1 j
    rw [this, norm_zero] at hn
    exact zero_ne_one hn
  -- the eigenvalues lie in `{0, …, s}`
  have hlamk : ∀ j, ∃ k : ℕ, k ≤ s ∧ lam j = k := by
    intro j
    have h1 := aeval_eigen H (b j).ofLp (lam j) (hbH j) (pN s)
    rw [hann, Matrix.zero_mulVec] at h1
    have h2 : (pN s).eval (lam j) = 0 := by
      by_contra hne
      apply hbne j
      have := congrArg (fun w => ((((pN s).eval (lam j) : ℝ) : ℂ))⁻¹ • w) h1
      simp only [smul_zero, smul_smul] at this
      rw [inv_mul_cancel₀ (by exact_mod_cast hne), one_smul] at this
      exact this.symm
    unfold pN at h2
    rw [eval_prod, Finset.prod_eq_zero_iff] at h2
    obtain ⟨k, hk', hk0⟩ := h2
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hk0
    exact ⟨k, by have := Finset.mem_range.mp hk'; omega, hk0⟩
  -- the operator on the eigenbasis
  set g : ι → ℝ := fun j => f.eval (lam j) - if lam j = 0 then 1 else 0 with hg
  set G := T (aeval H f - NLTMGauged.projOnto (NLTMGauged.matKer H)) with hG
  have hgb : ∀ j, G (b j) = ((g j : ℝ) : ℂ) • b j := by
    intro j
    rw [hG, map_sub, hproj, ContinuousLinearMap.sub_apply]
    have hf1 : T (aeval H f) (b j) = (((f.eval (lam j)) : ℝ) : ℂ) • b j := by
      apply (WithLp.linearEquiv 2 ℂ (ι → ℂ)).injective
      show (T (aeval H f) (b j)).ofLp = ((((f.eval (lam j)) : ℝ) : ℂ) • b j).ofLp
      rw [hT, Matrix.ofLp_toEuclideanCLM, aeval_eigen H _ (lam j) (hbH j) f, WithLp.ofLp_smul]
    rw [hf1]
    by_cases hj : lam j = 0
    · have hq1 : q (b j) = b j := by
        rw [hq, Submodule.starProjection_eq_self_iff, hK, Submodule.mem_map]
        refine ⟨(b j).ofLp, ?_, rfl⟩
        show Matrix.toLin' H (b j).ofLp = 0
        rw [Matrix.toLin'_apply, hbH j, hj]
        simp
      rw [hq1, hg]
      simp only [hj, if_true]
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    · have hq0 : q (b j) = 0 := by
        rw [hq, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
        intro u hu
        rw [hK, Submodule.mem_map] at hu
        obtain ⟨y, hy, rfl⟩ := hu
        have hy' : H *ᵥ y = 0 := by
          have := hy
          simp only [NLTMGauged.matKer, LinearMap.mem_ker, Matrix.toLin'_apply] at this
          exact this
        have hLy : h (L y) = 0 := by
          apply (WithLp.linearEquiv 2 ℂ (ι → ℂ)).injective
          show (h (L y)).ofLp = (0 : EuclideanSpace ℂ ι).ofLp
          rw [hh, Matrix.ofLp_toEuclideanCLM]
          exact hy'
        have h1 := hhsym (b j) (L y)
        rw [hhb j, hLy, inner_zero_right, inner_smul_left, Complex.conj_ofReal] at h1
        have hne : (lam j : ℂ) ≠ 0 := by exact_mod_cast hj
        exact (mul_eq_zero.mp h1).resolve_left hne
      rw [hq0, sub_zero, hg]
      simp only [hj, if_false, sub_zero]
  have hgabs : ∀ j, |g j| ≤ a := by
    intro j
    obtain ⟨k, hks, hk'⟩ := hlamk j
    by_cases hk0 : k = 0
    · subst hk0
      have hl0 : lam j = 0 := by rw [hk']; simp
      simp only [hg, hl0, if_true, h0, sub_self, abs_zero]
      exact ha
    · have hl : lam j ≠ 0 := by rw [hk']; exact_mod_cast hk0
      simp only [hg, hl, if_false, sub_zero]
      rw [hk']
      exact hk k (by omega) hks
  unfold NLTMGauged.opNorm
  apply ContinuousLinearMap.opNorm_le_bound _ ha
  intro v
  have hGv : G v = b.repr.symm (WithLp.toLp 2 (fun j => ((g j : ℝ) : ℂ) * b.repr v j)) := by
    rw [← b.sum_repr_symm]
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, hgb j, smul_smul]
    simp only [mul_comm]
  rw [hGv, LinearIsometryEquiv.norm_map, ← b.repr.norm_map v, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq, ← Real.sqrt_sq ha, ← Real.sqrt_mul (sq_nonneg a)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simp only [WithLp.ofLp_toLp]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hg2 : g j ^ 2 ≤ a ^ 2 := by
    have := hgabs j
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  exact mul_le_mul_of_nonneg_right hg2 (sq_nonneg _)

end NLTMGauged.AuxF1

open NLTMGauged

open NLTMGauged.AuxF1 in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (s : ℕ) (Pr : Fin s → Matrix ι ι ℂ)
    (hPr : ∀ j, IsOrthProj (Pr j)) (hcomm : ∀ j j', Pr j * Pr j' = Pr j' * Pr j)
    (a : ℝ) (ha0 : 0 < a) (ha : a < 1 / 2) :
    ∃ f : Polynomial ℝ,
      f.natDegree ≤ ⌈Real.sqrt s / 2 * Real.log (2 / a)⌉₊ ∧ f.eval 0 = 1 ∧
      opNorm (Polynomial.aeval (∑ j, (1 - Pr j)) f - projOnto (matKer (∑ j, (1 - Pr j)))) ≤ a ∧
      Polynomial.aeval (∑ j, (1 - Pr j)) f ∈
        Submodule.span ℂ {X | ∃ l : List (Fin s),
          l.length ≤ ⌈Real.sqrt s / 2 * Real.log (2 / a)⌉₊ ∧ X = (l.map Pr).prod} := by
  obtain ⟨f, hdeg, h0, hk⟩ := cheb_exists s a ha0 ha
  refine ⟨f, hdeg, h0, ?_, span_mem Pr _ f hdeg⟩
  have hHerm : (∑ j, (1 - Pr j)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (hPr j).2.eq]
  have hann : Polynomial.aeval (∑ j, (1 - Pr j)) (pN s) = 0 := by
    have := annihilate Pr (fun j => (hPr j).1) hcomm Finset.univ
    simpa using this
  exact opNorm_bound _ hHerm s hann f h0 a ha0.le hk
