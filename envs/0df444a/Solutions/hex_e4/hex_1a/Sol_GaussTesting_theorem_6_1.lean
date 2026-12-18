-- Prove2me | solution 1 for GaussTesting.theorem_6_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:57:28.182105+00:00
-- url     : https://prove2.me/submissions/3b2b1866-ccb2-4c97-88d7-6bcc793cae21
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b8.hex_f7.Thm_GaussTesting_theorem_3_5
import Theorems.hex_ec.hex_1e.Thm_GaussTesting_theorem_3_6
import Theorems.hex_5f.hex_4c.Thm_GaussTesting_lemma_6_4
import Theorems.hex_0f.hex_ea.Thm_GaussTesting_lemma_6_7

open GaussTesting

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace W31

lemma tpow_apply {ι : Type*} (k : ℕ) (ψ : Ell2 ι) (x : Fin k → ι) :
    tpow k ψ x = ∏ j, ψ (x j) := rfl

lemma permVec_tpow {ι : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k)) (ψ : Ell2 ι) :
    permVec σ (tpow k ψ) = tpow k ψ := by
  ext x
  rw [permVec_apply, tpow_apply, tpow_apply]
  exact Equiv.prod_comp σ.symm (fun j => ψ (x j))

lemma norm_permVec {ι : Type*} {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : Ell2 (Fin m → ι)) :
    ‖permVec σ f‖ = ‖f‖ := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
  congr 1
  exact Equiv.tsum_eq (Equiv.arrowCongr σ (Equiv.refl ι)) (fun y => ‖f y‖ ^ (2 : ENNReal).toReal)

/-- The register permutation as a continuous linear map. -/
noncomputable def permCLM {ι : Type*} {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Ell2 (Fin m → ι) →L[ℂ] Ell2 (Fin m → ι) :=
  LinearMap.mkContinuous
    { toFun := permVec σ
      map_add' := fun f g => by ext x; simp [permVec_apply]
      map_smul' := fun c f => by ext x; simp [permVec_apply] }
    1 (fun f => by simp [norm_permVec])

lemma permCLM_apply {ι : Type*} {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : Ell2 (Fin m → ι)) :
    permCLM σ f = permVec σ f := rfl

/-- A closed span of tensor powers is invariant under register permutations. -/
lemma perm_mem_closure_span_tpow {ι : Type*} {k : ℕ} (C : Set (Ell2 ι)) (σ : Equiv.Perm (Fin k))
    (f : Ell2 (Fin k → ι)) (hf : f ∈ (Submodule.span ℂ (tpow k '' C)).closure) :
    permVec σ f ∈ (Submodule.span ℂ (tpow k '' C)).closure := by
  rw [Submodule.mem_closure_iff] at hf ⊢
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hf ⊢
  rw [← permCLM_apply]
  refine map_mem_closure (permCLM σ).continuous hf ?_
  intro g hg
  have hle : Submodule.span ℂ (tpow k '' C) ≤
      (Submodule.span ℂ (tpow k '' C)).comap (permCLM (ι := ι) σ).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨φ, hφ, rfl⟩
    show permCLM σ (tpow k φ) ∈ Submodule.span ℂ (tpow k '' C)
    rw [permCLM_apply, permVec_tpow]
    exact Submodule.subset_span ⟨φ, hφ, rfl⟩
  exact hle hg

lemma proj_eq_self_iff {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) (v : Ell2 α) :
    proj K v = v ↔ v ∈ K := by
  unfold proj
  rw [Submodule.starProjection_eq_self_iff]
  rfl

lemma proj_isPositive {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) : (proj K).IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive]
  unfold proj
  rw [← Submodule.starProjection_bot (𝕜 := ℂ) (E := Ell2 α)]
  exact Submodule.starProjection_le_starProjection_iff.mpr bot_le

lemma one_sub_proj_isPositive {α : Type*} (K : ClosedSubmodule ℂ (Ell2 α)) :
    (1 - proj K).IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive, sub_nonneg]
  unfold proj
  rw [← Submodule.starProjection_top' (𝕜 := ℂ) (E := Ell2 α)]
  exact Submodule.starProjection_le_starProjection_iff.mpr le_top

/-- `q + I q'` for the quadratures of mode `j` is `√2 aⱼ`. -/
lemma quad_combo {n : ℕ} (j : Fin n) (f : (Fin n → ℕ) → ℂ) (x : Fin n → ℕ) :
    quadrature (Sum.inl j) f x + Complex.I * quadrature (Sum.inr j) f x =
      (2 / (Real.sqrt 2 : ℂ)) * lower j f x := by
  simp only [quadrature]
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)).ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

/-- The vacuum `|0ⁿ⟩` as an element of `ℓ²(ℕⁿ)`. -/
noncomputable def vac (n : ℕ) : Ell2 (Fin n → ℕ) := lp.single 2 (0 : Fin n → ℕ) (1 : ℂ)

lemma vac_apply (n : ℕ) (x : Fin n → ℕ) : vac n x = if x = 0 then 1 else 0 := by
  unfold vac
  rw [lp.single_apply]
  by_cases h : x = 0
  · subst h; simp
  · simp [h, Pi.single_apply]

lemma norm_vac (n : ℕ) : ‖vac n‖ = 1 := by
  unfold vac
  rw [lp.norm_single (by norm_num)]
  simp

lemma lower_vac {n : ℕ} (j : Fin n) (x : Fin n → ℕ) : lower j (fun y => vac n y) x = 0 := by
  simp only [lower]
  rw [vac_apply]
  have : Function.update x j (x j + 1) ≠ 0 := by
    intro h
    have := congrFun h j
    simp at this
  simp [this]

lemma vac_mem_Gb (n : ℕ) : vac n ∈ Gb n := by
  refine ⟨norm_vac n, 1, one_mem _, 0, ?_⟩
  intro j x
  rw [Fintype.sum_sum_type]
  simp only [Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false,
    Pi.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
  simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_one, Complex.ofReal_zero,
    mul_zero, zero_add, add_zero, mul_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have h := quad_combo j (fun y => vac n y) x
  rw [lower_vac, mul_zero] at h
  simpa [mul_comm] using h

end W31

/-- **Theorem 6.1.** Tolerant tester for bosonic Gaussian states (three copies per round). -/
theorem solution :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (δ ε₁ ε₂ : ℝ), 0 ≤ ε₁ → ε₁ < ε₂ → ε₂ < 1 → Real.sqrt (405 / 2) * ε₁ < ε₂ →
      0 < δ → δ ≤ 1 / 2 →
      ∃ T : BlockTester (Fin n → ℕ) 3, IsTester (Gb n) T ε₁ ε₂ δ ∧
        ((3 * T.rounds : ℕ) : ℝ) ≤ A * (Real.log (1 / δ) / (ε₂ - Real.sqrt (405 / 2) * ε₁) ^ 2) := by
  obtain ⟨A₀, hA₀, h36⟩ := theorem_3_6
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3 * (2 * A₀ / (2 / 135) + 1 / Real.log 2), by positivity, ?_⟩
  intro n δ ε₁ ε₂ h0 h12 h21 hβ hδ hδ'
  -- the sandwich bound of Theorem 3.5 with `k = 3`, `m = 7`, `Δ = 7/45` (Lemma 6.7)
  have hbounds : ∀ ψ : Ell2 (Fin n → ℕ), ‖ψ‖ = 1 →
      (2 / 135 : ℝ) * distTo ψ (Gb n) ^ 2 ≤
          1 - (inner ℂ (tpow 3 ψ) (proj (topIrrep n 3) (tpow 3 ψ))).re ∧
        1 - (inner ℂ (tpow 3 ψ) (proj (topIrrep n 3) (tpow 3 ψ))).re ≤
          3 * distTo ψ (Gb n) ^ 2 := by
    intro ψ hψ
    have h35 := theorem_3_5 (Gb n) 3 7 (topIrrep n 3) (7 / 45) ⟨_, W31.vac_mem_Gb n⟩
      (fun φ hφ => hφ.1) (by norm_num) (by norm_num)
      (fun σ f hf => W31.perm_mem_closure_span_tpow _ σ f hf)
      (fun φ hφ => by rw [W31.proj_eq_self_iff]; exact lemma_6_4.2 n 3 le_rfl φ hφ)
      (by norm_num) (by norm_num) (lemma_6_7 n) ψ hψ
    have hα : min (1 / 2 : ℝ) ((((7 : ℕ) : ℝ) * ((7 : ℕ) - 1) * (7 / 45) - ((3 : ℕ) : ℝ) * ((3 : ℕ) - 1)) /
        ((((7 : ℕ) : ℝ) - (3 : ℕ)) * ((7 : ℕ) + (3 : ℕ) - 1))) = 2 / 135 := by norm_num
    rw [hα] at h35
    exact h35
  have hE₀ := W31.proj_isPositive (topIrrep n 3)
  have hE₁ := W31.one_sub_proj_isPositive (topIrrep n 3)
  have hsq : Real.sqrt (3 / (2 / 135)) = Real.sqrt (405 / 2) := by norm_num
  set β := Real.sqrt (405 / 2) with hβdef
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  set x := ε₂ - β * ε₁ with hxdef
  have hx0 : 0 < x := by rw [hxdef]; linarith
  have hx1 : x ≤ 1 := by
    have : 0 ≤ β * ε₁ := mul_nonneg hβ0 h0
    rw [hxdef]; linarith
  set L := Real.log (1 / δ) with hLdef
  have hL2 : Real.log 2 ≤ L := by
    rw [hLdef]
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]; linarith
  have hL0 : 0 < L := lt_of_lt_of_le hl2 hL2
  have hδ2 : 0 < δ / 2 := by positivity
  have hlogδ' : Real.log (1 / (δ / 2)) = Real.log 2 + L := by
    rw [hLdef, show (1 : ℝ) / (δ / 2) = 2 * (1 / δ) by field_simp]
    rw [Real.log_mul (by norm_num) (by positivity)]
  set t : ℕ := ⌈A₀ * Real.log (1 / (δ / 2)) / ((2 / 135) * x ^ 2)⌉₊ with htdef
  have htest := h36 (Gb n) (proj (topIrrep n 3)) hE₀ hE₁ 3 (2 / 135) ⟨_, W31.vac_mem_Gb n⟩
    (fun φ hφ => hφ.1) (by norm_num) (by norm_num) (by norm_num) hbounds (δ / 2) ε₁ ε₂ hδ2
    (by linarith) h0 h12 h21.le (by rw [hsq]; exact hβ) t
    (by rw [hsq]; exact Nat.le_ceil _)
  refine ⟨algorithm1 (proj (topIrrep n 3)) hE₀ hE₁ t ε₁ ε₂ 3 (2 / 135), ?_, ?_⟩
  · intro ψ hψ
    obtain ⟨h1, h2⟩ := htest ψ hψ
    exact ⟨fun h => by linarith [h1 h], fun h => by linarith [h2 h]⟩
  · show ((3 * t : ℕ) : ℝ) ≤ _
    have hx2 : 0 < x ^ 2 := by positivity
    have hx21 : x ^ 2 ≤ 1 := by nlinarith
    have harg : 0 ≤ A₀ * Real.log (1 / (δ / 2)) / ((2 / 135) * x ^ 2) := by
      rw [hlogδ']; positivity
    have ht : (t : ℝ) ≤ A₀ * Real.log (1 / (δ / 2)) / ((2 / 135) * x ^ 2) + 1 :=
      (Nat.ceil_lt_add_one harg).le
    have h1 : A₀ * Real.log (1 / (δ / 2)) / ((2 / 135) * x ^ 2) ≤
        (2 * A₀ / (2 / 135)) * (L / x ^ 2) := by
      rw [hlogδ', div_le_iff₀ (by positivity)]
      have : (2 * A₀ / (2 / 135)) * (L / x ^ 2) * ((2 / 135) * x ^ 2) = 2 * A₀ * L := by
        field_simp
      rw [this]
      nlinarith
    have h2 : (1 : ℝ) ≤ (1 / Real.log 2) * (L / x ^ 2) := by
      rw [div_mul_div_comm, one_mul, le_div_iff₀ (by positivity), one_mul]
      calc Real.log 2 * x ^ 2 ≤ Real.log 2 * 1 := by gcongr
        _ ≤ L := by linarith
    push_cast
    nlinarith
