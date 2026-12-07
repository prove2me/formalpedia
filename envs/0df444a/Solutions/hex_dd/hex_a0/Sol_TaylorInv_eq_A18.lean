-- Prove2me | solution 1 for TaylorInv.eq_A18
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-07T04:37:35.083088+00:00
-- url     : https://prove2.me/submissions/cf83c62d-f521-4d50-9a1b-2a4adc2d2ea0

import Mathlib
import Definitions.hex_d1.hex_42.Def_TaylorInv_Policies

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace TaylorInv

noncomputable def signedFeature {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model J P Ω) (μ : Measure Ω) (sgn : ℝ) (q : Fin J × Fin P) (ω : Ω) : ℝ :=
  (sgn*M.β q.1 q.2)*(M.X q.1 q.2 ω - ∫ o, M.X q.1 q.2 o ∂μ)

theorem signedFeature_sum {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : Model J P Ω) (μ : Measure Ω) (sgn : ℝ) (ω : Ω) :
    (∑ q : Fin J × Fin P, signedFeature M μ sgn q ω) = sgn * M.centredSum μ ω := by
  rw [Fintype.sum_prod_type]
  simp only [signedFeature,Model.centredSum,Finset.mul_sum,mul_assoc]

theorem signed_hoeffding {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (δ : ℝ) (hδ : 0 ≤ δ) (sgn : ℝ) (hs : sgn = 1 ∨ sgn = -1) :
    μ.real {ω | δ ≤ sgn * M.centredSum μ ω} ≤
      Real.exp (-δ^2/(2*Mbar^2*∑ j, ∑ p, M.β j p^2)) := by
  let c0 : ℝ≥0 := ((‖Mbar - (-Mbar)‖₊ / 2)^2)
  let c (q : Fin J × Fin P) : ℝ≥0 :=
    ⟨(sgn*M.β q.1 q.2)^2, sq_nonneg _⟩ * c0
  have hind : iIndepFun (signedFeature M μ sgn) μ := by
    exact hA.X_indep.comp (fun q y => (sgn*M.β q.1 q.2)*(y - ∫ o, M.X q.1 q.2 o ∂μ))
      (fun q => measurable_const.mul (measurable_id.sub_const _))
  have hsub : ∀ q ∈ (Finset.univ : Finset (Fin J × Fin P)),
      HasSubgaussianMGF (signedFeature M μ sgn q) (c q) μ := by
    intro q hq
    have H := hasSubgaussianMGF_of_mem_Icc (X := M.X q.1 q.2) (μ := μ)
      (a := -Mbar) (b := Mbar) (hA.X_measurable q.1 q.2).aemeasurable
      ((hA.X_bound q.1 q.2).mono fun o H => abs_le.mp H)
    exact H.const_mul (sgn*M.β q.1 q.2)
  have hc0 : (c0 : ℝ) = Mbar^2 := by
    simp only [c0,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,coe_nnnorm,Real.norm_eq_abs]
    rw [show Mbar - -Mbar = 2*Mbar by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),sq_abs]
  have hsign : sgn^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hc (q : Fin J × Fin P) : (c q : ℝ) = Mbar^2*(M.β q.1 q.2)^2 := by
    change (sgn*M.β q.1 q.2)^2 * (c0 : ℝ) = _
    simp [hc0,mul_pow,hsign,mul_comm]
  have hcSum : ((∑ q : Fin J×Fin P, c q : ℝ≥0) : ℝ) = Mbar^2 * ∑ j, ∑ p, M.β j p^2 := by
    push_cast
    simp only [hc,Fintype.sum_prod_type,Finset.mul_sum]
  have ht := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hδ
  simp only [signedFeature_sum,hcSum] at ht
  convert ht using 2 <;> ring

theorem absolute_hoeffding {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    μ {ω | δ ≤ |M.centredSum μ ω|}
        ≤ ENNReal.ofReal (2 * Real.exp (-δ ^ 2 / (2 * Mbar ^ 2 * ∑ j, ∑ p, M.β j p ^ 2))) := by
  let A : Set Ω := {ω | δ ≤ M.centredSum μ ω}
  let B : Set Ω := {ω | δ ≤ -M.centredSum μ ω}
  have hsub : {ω | δ ≤ |M.centredSum μ ω|} ⊆ A ∪ B := by
    intro ω h
    change δ ≤ |M.centredSum μ ω| at h
    by_cases h0 : 0 ≤ M.centredSum μ ω
    · left
      change δ ≤ M.centredSum μ ω
      simpa only [abs_of_nonneg h0] using h
    · right
      change δ ≤ -M.centredSum μ ω
      simpa only [abs_of_neg (lt_of_not_ge h0)] using h
  have p := signed_hoeffding M hA δ hδ 1 (Or.inl rfl)
  have q := signed_hoeffding M hA δ hδ (-1) (Or.inr rfl)
  simp only [one_mul] at p
  simp only [neg_one_mul] at q
  have hfinite : μ {ω | δ ≤ |M.centredSum μ ω|} ≠ ∞ := measure_ne_top _ _
  rw [← ofReal_measureReal hfinite]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ μ.real (A ∪ B) := measureReal_mono hsub
    _ ≤ μ.real A + μ.real B := measureReal_union_le _ _
    _ ≤ _ := by simpa only [two_mul] using add_le_add p q

#print axioms signed_hoeffding
#print axioms absolute_hoeffding
end TaylorInv

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace TaylorInv

theorem sq_coeff_sum_le {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
    (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ) :
    (∑ j, ∑ p, M.β j p^2) ≤ (J:ℝ)*(P:ℝ)*Bbar^2 := by
  calc
    _ ≤ ∑ _ : Fin J, ∑ _ : Fin P, Bbar^2 := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro p hp
      have hb := hA.β_le j p
      rw [← sq_abs (M.β j p)]
      exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

theorem sq_coeff_sum_zero_imp_empty {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
    (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (h0 : (∑ j, ∑ p, M.β j p^2) = 0) : J = 0 := by
  by_contra hJ
  let j : Fin J := ⟨0,Nat.pos_of_ne_zero hJ⟩
  apply hA.β_ne_zero j
  funext p
  have H1 : M.β j p^2 ≤ ∑ k, M.β j k^2 :=
    Finset.single_le_sum (f := fun k : Fin P => M.β j k^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ _)
  have H2 : (∑ k, M.β j k^2) ≤ ∑ i, ∑ k, M.β i k^2 :=
    Finset.single_le_sum (f := fun i : Fin J => ∑ k, M.β i k^2)
      (fun i _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ _)
  have H3 : M.β j p^2 ≤ 0 := h0 ▸ H1.trans H2
  have E := le_antisymm H3 (sq_nonneg (M.β j p))
  simpa only [pow_two, mul_self_eq_zero, Pi.zero_apply] using E

theorem coarse_hoeffding_rhs {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Model J P Ω) {Dbar ϵbar Bbar Mbar σbar : ℝ}
    (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ) (δ : ℝ) :
    2 * Real.exp (-δ ^ 2 / (2 * Mbar ^ 2 * ∑ j, ∑ p, M.β j p ^ 2)) ≤
      2 * Real.exp (-δ ^ 2 / (2 * J * P * Mbar ^ 2 * Bbar ^ 2)) := by
  let S := ∑ j, ∑ p, M.β j p^2
  let U := 2*Mbar^2*S
  let V := 2*(J:ℝ)*(P:ℝ)*Mbar^2*Bbar^2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hUV : U ≤ V := by
    dsimp [U,V]
    calc
      _ ≤ 2*Mbar^2*((J:ℝ)*(P:ℝ)*Bbar^2) :=
        mul_le_mul_of_nonneg_left (sq_coeff_sum_le M hA) (by positivity)
      _ = _ := by ring
  change 2*Real.exp (-δ^2/U) ≤ 2*Real.exp (-δ^2/V)
  by_cases hu : U=0
  · have hv : V=0 := by
      by_cases hm : Mbar=0
      · simp [V,hm]
      · have hb : (0 : ℝ) < 2*Mbar^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hm)
        have hsz : S=0 := (mul_eq_zero.mp hu).resolve_left hb.ne'
        have hJ := sq_coeff_sum_zero_imp_empty M hA hsz
        simp [V,hJ]
    rw [hu,hv]
  · have hUp := lt_of_le_of_ne hU (Ne.symm hu)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg δ) hUp hUV

#print axioms sq_coeff_sum_zero_imp_empty
#print axioms coarse_hoeffding_rhs
end TaylorInv

open MeasureTheory ProbabilityTheory TaylorInv
open scoped BigOperators

theorem solution {J P : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Model J P Ω)
    {Dbar ϵbar Bbar Mbar σbar : ℝ} (hA : M.Assumptions Dbar ϵbar Bbar Mbar σbar μ)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    μ {ω | δ ≤ |M.centredSum μ ω|}
        ≤ ENNReal.ofReal (2 * Real.exp (-δ ^ 2 / (2 * Mbar ^ 2 * ∑ j, ∑ p, M.β j p ^ 2))) ∧
      2 * Real.exp (-δ ^ 2 / (2 * Mbar ^ 2 * ∑ j, ∑ p, M.β j p ^ 2))
        ≤ 2 * Real.exp (-δ ^ 2 / (2 * J * P * Mbar ^ 2 * Bbar ^ 2)) :=
  ⟨absolute_hoeffding M hA δ hδ,coarse_hoeffding_rhs M hA δ⟩

#print axioms solution
