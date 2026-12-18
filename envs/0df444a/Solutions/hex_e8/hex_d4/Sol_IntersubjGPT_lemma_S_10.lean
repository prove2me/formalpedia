-- Prove2me | solution 1 for IntersubjGPT.lemma_S_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:41:21.059387+00:00
-- url     : https://prove2.me/submissions/ed215092-9866-4b19-a496-7436ca2f51d9

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Definitions.hex_23.hex_57.Def_IntersubjGPT_EVM

open IntersubjGPT MeasureTheory

universe u

section EVMlemmas

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}

/-- Finite sums of affine functions are affine. -/
private lemma s10_isAffineOn_sum {ι : Type*} (F : Finset ι) (f : ι → S → ℝ)
    (h : ∀ i ∈ F, IsAffineOn S (f i)) : IsAffineOn S (∑ i ∈ F, f i) := by
  intro s t r θ h0 h1 hr
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl (fun i hi => h i hi s t r θ h0 h1 hr), Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]

variable {X : Type*} [MeasurableSpace X]

private lemma s10_evm_empty {D : Set X → S → ℝ} (hD : IsEVM (effects S) 1 (gptEval S) D) : D ∅ = 0 := by
  funext s
  have h := hD.2.2.2 (fun _ => ∅) (fun _ => MeasurableSet.empty)
    (fun i j _ => by simp [Function.onFun]) s
  simp only [gptEval, Set.iUnion_empty] at h
  have hs : Summable (fun _ : ℕ => D ∅ s) := h.summable
  rw [summable_const_iff] at hs
  simpa using hs

private lemma s10_evm_union {D : Set X → S → ℝ} (hD : IsEVM (effects S) 1 (gptEval S) D) {P Q : Set X}
    (hP : MeasurableSet P) (hQ : MeasurableSet Q) (hPQ : Disjoint P Q) :
    D (P ∪ Q) = D P + D Q := by
  classical
  funext s
  let U : ℕ → Set X := fun n => if n = 0 then P else if n = 1 then Q else ∅
  have hU : ∀ n, MeasurableSet (U n) := by
    intro n; simp only [U]; split_ifs
    · exact hP
    · exact hQ
    · exact MeasurableSet.empty
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    simp only [Function.onFun, U]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> subst_vars <;>
      first | exact absurd rfl hij | exact hPQ | exact hPQ.symm | simp
  have hunion : (⋃ n, U n) = P ∪ Q := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, U]
    constructor
    · rintro ⟨n, hn⟩
      split_ifs at hn with h1 h2
      · exact Or.inl hn
      · exact Or.inr hn
      · exact absurd hn (Set.notMem_empty x)
    · rintro (h | h)
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
  have h1 := hD.2.2.2 U hU hdisj s
  rw [hunion] at h1
  have h2 : HasSum (fun n => gptEval S s (D (U n))) (∑ n ∈ ({0, 1} : Finset ℕ), gptEval S s (D (U n))) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    have hn0 : n ≠ 0 := fun h => hn (by simp [h])
    have hn1 : n ≠ 1 := fun h => hn (by simp [h])
    simp only [gptEval, U, hn0, hn1, if_false, s10_evm_empty hD, Pi.zero_apply]
  have := h1.unique h2
  simp only [gptEval] at this
  rw [this, Finset.sum_pair (by norm_num)]
  simp [U]

end EVMlemmas

/-- Monotonicity of an EVM on measurable sets. -/
private lemma s10_evm_mono {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X : Type*} [MeasurableSpace X] {D : Set X → S → ℝ}
    (hD : IsEVM (effects S) 1 (gptEval S) D) {P Q : Set X} (hP : MeasurableSet P)
    (hQ : MeasurableSet Q) (hPQ : P ⊆ Q) : D P ≤ D Q := by
  have e : Q = P ∪ (Q \ P) := (Set.union_diff_cancel hPQ).symm
  rw [e, s10_evm_union hD hP (hQ.diff hP) Set.disjoint_sdiff_right]
  exact le_add_of_nonneg_right (hD.1 _ (hQ.diff hP)).2.1

open Classical in
/-- Splicing two EVMs on `X × Y` along a measurable set `V₀` in the second factor. -/
private lemma s10_splice_evm {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (D Δ : Set (X × Y) → S → ℝ)
    (hD : IsEVM (effects S) 1 (gptEval S) D) (hΔ : IsEVM (effects S) 1 (gptEval S) Δ)
    (V₀ : Set Y) (hV₀ : MeasurableSet V₀)
    (h1 : D (Set.univ ×ˢ V₀) + Δ (Set.univ ×ˢ V₀ᶜ) = 1) :
    (fun U : Set X => if MeasurableSet U then D (U ×ˢ V₀) + Δ (U ×ˢ V₀ᶜ) else 0) ∈
      EVMs (effects S) 1 (gptEval S) X := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hU
    simp only [if_pos hU]
    have hD1 := hD.1 _ (hU.prod hV₀)
    have hΔ1 := hΔ.1 _ (hU.prod hV₀.compl)
    refine ⟨?_, ?_, ?_⟩
    · intro s t r θ h0 h1 hr
      simp only [Pi.add_apply]
      rw [hD1.1 s t r θ h0 h1 hr, hΔ1.1 s t r θ h0 h1 hr]
      ring
    · exact add_nonneg hD1.2.1 hΔ1.2.1
    · rw [← h1]
      exact add_le_add
        (s10_evm_mono hD (hU.prod hV₀) (MeasurableSet.univ.prod hV₀)
          (Set.prod_mono (Set.subset_univ _) le_rfl))
        (s10_evm_mono hΔ (hU.prod hV₀.compl) (MeasurableSet.univ.prod hV₀.compl)
          (Set.prod_mono (Set.subset_univ _) le_rfl))
  · intro U hU
    simp only [if_neg hU]
  · simp only [MeasurableSet.univ, if_true]
    exact h1
  · intro U hU hdisj s
    have hA := hD.2.2.2 (fun n => U n ×ˢ V₀) (fun n => (hU n).prod hV₀)
      (fun i j hij => Set.disjoint_prod.mpr (Or.inl (hdisj hij))) s
    have hB := hΔ.2.2.2 (fun n => U n ×ˢ V₀ᶜ) (fun n => (hU n).prod hV₀.compl)
      (fun i j hij => Set.disjoint_prod.mpr (Or.inl (hdisj hij))) s
    rw [← Set.iUnion_prod_const] at hA hB
    simp only [gptEval] at hA hB ⊢
    rw [if_pos (MeasurableSet.iUnion hU)]
    have e : (fun n => (if MeasurableSet (U n) then D (U n ×ˢ V₀) + Δ (U n ×ˢ V₀ᶜ) else 0) s) =
        fun n => D (U n ×ˢ V₀) s + Δ (U n ×ˢ V₀ᶜ) s := by
      funext n; rw [if_pos (hU n)]; rfl
    rw [e]
    exact hA.add hB

/-- Complement rule for EVMs. -/
private lemma s10_evm_compl {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X : Type*} [MeasurableSpace X] {D : Set X → S → ℝ}
    (hD : IsEVM (effects S) 1 (gptEval S) D) {P : Set X} (hP : MeasurableSet P) :
    D Pᶜ = 1 - D P := by
  have h := s10_evm_union hD hP hP.compl disjoint_compl_right
  rw [Set.union_compl_self, hD.2.2.1] at h
  rw [h]; abel

/-- Two EVMs on a product agreeing on measurable rectangles are equal. -/
private lemma s10_evm_ext {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {C₁ C₂ : Set (X × Y) → S → ℝ}
    (h₁ : IsEVM (effects S) 1 (gptEval S) C₁) (h₂ : IsEVM (effects S) 1 (gptEval S) C₂)
    (hrect : ∀ U V, MeasurableSet U → MeasurableSet V → C₁ (U ×ˢ V) = C₂ (U ×ˢ V)) :
    C₁ = C₂ := by
  funext W
  by_cases hW : MeasurableSet W
  · refine MeasurableSpace.induction_on_inter (C := fun W _ => C₁ W = C₂ W)
      generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ W hW
    · rw [s10_evm_empty h₁, s10_evm_empty h₂]
    · rintro t ⟨U, hU, V, hV, rfl⟩
      exact hrect U V hU hV
    · intro t ht h
      rw [s10_evm_compl h₁ ht, s10_evm_compl h₂ ht, h]
    · intro f hdisj hfm hf
      funext s
      have e1 := h₁.2.2.2 f hfm hdisj s
      have e2 := h₂.2.2.2 f hfm hdisj s
      simp only [gptEval] at e1 e2
      simp only [hf] at e1
      exact e1.unique e2
  · rw [h₁.2.1 W hW, h₂.2.1 W hW]

/-- The coin-tossing EVM of a probability measure is an EVM. -/
private lemma s10_coin_evm {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] :
    coinEVM (1 : S → ℝ) μ ∈ EVMs (effects S) 1 (gptEval S) Y := by
  classical
  refine ⟨fun W hW => ?_, fun W hW => ?_, ?_, ?_⟩
  · simp only [coinEVM, if_pos hW]
    refine ⟨fun s t r θ _ _ _ => ?_, fun s => ?_, fun s => ?_⟩
    · simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; ring
    · simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply]
      exact ENNReal.toReal_nonneg
    · simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      have : μ W ≤ 1 := prob_le_one
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  · simp only [coinEVM, if_neg hW]
  · simp [coinEVM]
  · intro U hU hdisj s
    simp only [gptEval, coinEVM, if_pos (hU _), if_pos (MeasurableSet.iUnion hU),
      Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [measure_iUnion hdisj hU]
    have hfin : ∀ n, μ (U n) ≠ ⊤ := fun n => measure_ne_top μ _
    rw [ENNReal.tsum_toReal_eq hfin]
    refine (ENNReal.summable_toReal ?_).hasSum
    rw [← measure_iUnion hdisj hU]
    exact measure_ne_top μ _

/-- (i) ⇒ (ii): an extreme EVM has at most one joint measurement with any EVM. -/
private lemma s10_unique_of_extreme {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (A : Set X → S → ℝ)
    (hA : A ∈ Set.extremePoints ℝ (EVMs (effects S) 1 (gptEval S) X))
    (B : Set Y → S → ℝ) (hB : B ∈ EVMs (effects S) 1 (gptEval S) Y) :
    (JMevm (effects S) 1 (gptEval S) A B).Subsingleton := by
  classical
  have hAevm : A ∈ EVMs (effects S) 1 (gptEval S) X := hA.1
  intro C₁ hC₁ C₂ hC₂
  obtain ⟨h₁, h₁A, h₁B⟩ := hC₁
  obtain ⟨h₂, h₂A, h₂B⟩ := hC₂
  refine s10_evm_ext h₁ h₂ fun U V₀ hU hV₀ => ?_
  have hsum : ∀ (F : Set (X × Y) → S → ℝ), IsEVM (effects S) 1 (gptEval S) F →
      ∀ U, MeasurableSet U → F (U ×ˢ V₀) + F (U ×ˢ V₀ᶜ) = F (U ×ˢ Set.univ) := by
    intro F hF U hU
    rw [← s10_evm_union hF (hU.prod hV₀) (hU.prod hV₀.compl)
      (Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)), ← Set.prod_union,
      Set.union_compl_self]
  have hB1 : B V₀ + B V₀ᶜ = 1 := by
    rw [← s10_evm_union hB hV₀ hV₀.compl disjoint_compl_right, Set.union_compl_self]
    exact hB.2.2.1
  let D₁ : Set X → S → ℝ := fun U =>
    if MeasurableSet U then C₁ (U ×ˢ V₀) + C₂ (U ×ˢ V₀ᶜ) else 0
  let D₂ : Set X → S → ℝ := fun U =>
    if MeasurableSet U then C₂ (U ×ˢ V₀) + C₁ (U ×ˢ V₀ᶜ) else 0
  have hD₁ : D₁ ∈ EVMs (effects S) 1 (gptEval S) X := by
    refine s10_splice_evm C₁ C₂ h₁ h₂ V₀ hV₀ ?_
    rw [h₁B V₀ hV₀, h₂B V₀ᶜ hV₀.compl, hB1]
  have hD₂ : D₂ ∈ EVMs (effects S) 1 (gptEval S) X := by
    refine s10_splice_evm C₂ C₁ h₂ h₁ V₀ hV₀ ?_
    rw [h₂B V₀ hV₀, h₁B V₀ᶜ hV₀.compl, hB1]
  have hseg : A ∈ openSegment ℝ D₁ D₂ := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext U
    by_cases hU : MeasurableSet U
    · simp only [Pi.add_apply, Pi.smul_apply, D₁, D₂, if_pos hU]
      have e1 := hsum C₁ h₁ U hU
      have e2 := hsum C₂ h₂ U hU
      rw [h₁A U hU] at e1
      rw [h₂A U hU] at e2
      rw [← smul_add,
        show C₁ (U ×ˢ V₀) + C₂ (U ×ˢ V₀ᶜ) + (C₂ (U ×ˢ V₀) + C₁ (U ×ˢ V₀ᶜ)) =
          (C₁ (U ×ˢ V₀) + C₁ (U ×ˢ V₀ᶜ)) + (C₂ (U ×ˢ V₀) + C₂ (U ×ˢ V₀ᶜ)) by abel, e1, e2]
      rw [← two_smul ℝ (A U), smul_smul]
      norm_num
    · simp only [Pi.add_apply, Pi.smul_apply, D₁, D₂, if_neg hU, smul_zero, add_zero]
      exact (hAevm.2.1 U hU).symm
  have hEq : D₁ = A := hA.2 hD₁ hD₂ hseg
  have h := congrFun hEq U
  simp only [D₁, if_pos hU] at h
  have e2 := hsum C₂ h₂ U hU
  rw [h₂A U hU, ← h] at e2
  exact (add_right_cancel e2).symm

section ProdEVM

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
  {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma s10_sec_set {Z : Set (X × Y)} (hZ : MeasurableSet Z) (y : Y) :
    MeasurableSet ((fun x => (x, y)) ⁻¹' Z) := measurable_prodMk_right hZ

private lemma s10_sec_union {C : Set X → S → ℝ} (hC : IsEVM (effects S) 1 (gptEval S) C) (s : S)
    (f : ℕ → Set (X × Y)) (hfm : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Function.onFun Disjoint f)) (y : Y) :
    ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' ⋃ i, f i) s) =
      ∑' i, ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' f i) s) := by
  have hs := hC.2.2.2 (fun i => (fun x => (x, y)) ⁻¹' f i) (fun i => s10_sec_set (hfm i) y)
    (fun i j hij => (hdisj hij).preimage _) s
  simp only [gptEval] at hs
  rw [Set.preimage_iUnion, ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun i => (hC.1 _ (s10_sec_set (hfm i) y)).2.1 s) hs.summable]

private lemma s10_sec_meas {C : Set X → S → ℝ} (hC : IsEVM (effects S) 1 (gptEval S) C)
    (s : S) : ∀ Z, MeasurableSet Z →
      Measurable (fun y : Y => C ((fun x => (x, y)) ⁻¹' Z) s) := by
  intro Z hZ
  refine MeasurableSpace.induction_on_inter
    (C := fun Z _ => Measurable (fun y : Y => C ((fun x => (x, y)) ⁻¹' Z) s))
    generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ Z hZ
  · simp only [Set.preimage_empty, s10_evm_empty hC]
    exact measurable_const
  · rintro t ⟨U, hU, V, hV, rfl⟩
    have e : (fun y : Y => C ((fun x => (x, y)) ⁻¹' (U ×ˢ V)) s) =
        V.indicator (fun _ => C U s) := by
      funext y
      by_cases hy : y ∈ V
      · simp [Set.indicator_of_mem hy, Set.mk_preimage_prod_left hy]
      · simp [Set.indicator_of_notMem hy, Set.mk_preimage_prod_left_eq_empty hy, s10_evm_empty hC]
    rw [e]
    exact measurable_const.indicator hV
  · intro t ht h
    have e : (fun y : Y => C ((fun x => (x, y)) ⁻¹' tᶜ) s) =
        fun y => 1 - C ((fun x => (x, y)) ⁻¹' t) s := by
      funext y
      rw [Set.preimage_compl, s10_evm_compl hC (s10_sec_set ht y)]
      simp
    rw [e]
    exact measurable_const.sub h
  · intro f hdisj hfm hf
    have e : (fun y : Y => C ((fun x => (x, y)) ⁻¹' ⋃ i, f i) s) =
        fun y => (∑' i, ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' f i) s)).toReal := by
      funext y
      rw [← s10_sec_union hC s f hfm hdisj y, ENNReal.toReal_ofReal
        ((hC.1 _ (s10_sec_set (MeasurableSet.iUnion hfm) y)).2.1 s)]
    rw [e]
    exact (Measurable.ennreal_tsum fun i => ENNReal.measurable_ofReal.comp (hf i)).ennreal_toReal

open Classical in
/-- The product of an EVM on `X` with a finite measure on `Y`. -/
private noncomputable def s10_prod (C : Set X → S → ℝ) (ν : Measure Y) :
    Set (X × Y) → S → ℝ :=
  fun Z => if MeasurableSet Z then
    fun s => (∫⁻ y, ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' Z) s) ∂ν).toReal else 0

private lemma s10_lint_le {C : Set X → S → ℝ} (hC : IsEVM (effects S) 1 (gptEval S) C)
    (ν : Measure Y) (s : S) {Z : Set (X × Y)} (hZ : MeasurableSet Z) :
    ∫⁻ y, ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' Z) s) ∂ν ≤ ν Set.univ := by
  calc ∫⁻ y, ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' Z) s) ∂ν ≤ ∫⁻ _, 1 ∂ν := by
        refine lintegral_mono fun y => ?_
        rw [ENNReal.ofReal_le_one]
        exact (hC.1 _ (s10_sec_set hZ y)).2.2 s
    _ = ν Set.univ := by simp

private lemma s10_prod_rect {C : Set X → S → ℝ} (hC : IsEVM (effects S) 1 (gptEval S) C)
    (ν : Measure Y) {U : Set X} {V : Set Y} (hU : MeasurableSet U) (hV : MeasurableSet V) :
    s10_prod C ν (U ×ˢ V) = (ν V).toReal • C U := by
  classical
  funext s
  simp only [s10_prod, if_pos (hU.prod hV), Pi.smul_apply, smul_eq_mul]
  have e : (fun y => ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' (U ×ˢ V)) s)) =
      V.indicator (fun _ => ENNReal.ofReal (C U s)) := by
    funext y
    by_cases hy : y ∈ V
    · simp [Set.indicator_of_mem hy, Set.mk_preimage_prod_left hy]
    · simp [Set.indicator_of_notMem hy, Set.mk_preimage_prod_left_eq_empty hy, s10_evm_empty hC]
  rw [e, lintegral_indicator_const hV, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ((hC.1 U hU).2.1 s), mul_comm]

private lemma s10_prod_affine {C : Set X → S → ℝ} (hC : IsEVM (effects S) 1 (gptEval S) C)
    (ν : Measure Y) [IsFiniteMeasure ν] {Z : Set (X × Y)} (hZ : MeasurableSet Z) :
    IsAffineOn S (s10_prod C ν Z) := by
  classical
  intro s t r θ h0 h1 hr
  simp only [s10_prod, if_pos hZ]
  have hpt : ∀ y, ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' Z) r) =
      ENNReal.ofReal θ * ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' Z) s) +
        ENNReal.ofReal (1 - θ) * ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' Z) t) := by
    intro y
    have hc := hC.1 _ (s10_sec_set hZ y)
    rw [hc.1 s t r θ h0 h1 hr, ENNReal.ofReal_add (mul_nonneg h0 (hc.2.1 s))
      (mul_nonneg (by linarith) (hc.2.1 t)), ENNReal.ofReal_mul h0,
      ENNReal.ofReal_mul (by linarith)]
  simp_rw [hpt]
  have ms : Measurable (fun y => ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' Z) s)) :=
    ENNReal.measurable_ofReal.comp (s10_sec_meas (Y := Y) hC s Z hZ)
  have mt : Measurable (fun y => ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' Z) t)) :=
    ENNReal.measurable_ofReal.comp (s10_sec_meas (Y := Y) hC t Z hZ)
  have ms' : Measurable (fun y => ENNReal.ofReal θ *
      ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' Z) s)) := measurable_const.mul ms
  rw [lintegral_add_left ms', lintegral_const_mul _ ms, lintegral_const_mul _ mt]
  have hs := s10_lint_le hC ν s hZ
  have ht := s10_lint_le hC ν t hZ
  have hfs : ∫⁻ y, ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' Z) s) ∂ν ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top ν _) hs
  have hft : ∫⁻ y, ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' Z) t) ∂ν ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top ν _) ht
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfs)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hft), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]

private lemma s10_prod_le {C : Set X → S → ℝ} (hC : IsEVM (effects S) 1 (gptEval S) C)
    (ν : Measure Y) [IsFiniteMeasure ν] (Z : Set (X × Y)) (s : S) :
    0 ≤ s10_prod C ν Z s ∧ s10_prod C ν Z s ≤ (ν Set.univ).toReal := by
  classical
  by_cases hZ : MeasurableSet Z
  · simp only [s10_prod, if_pos hZ]
    exact ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_mono (measure_ne_top ν _) (s10_lint_le hC ν s hZ)⟩
  · simp only [s10_prod, if_neg hZ, Pi.zero_apply]
    exact ⟨le_refl 0, ENNReal.toReal_nonneg⟩

private lemma s10_prod_sum {C : Set X → S → ℝ} (hC : IsEVM (effects S) 1 (gptEval S) C)
    (ν : Measure Y) [IsFiniteMeasure ν] (f : ℕ → Set (X × Y)) (hfm : ∀ i, MeasurableSet (f i))
    (hdisj : Pairwise (Function.onFun Disjoint f)) (s : S) :
    HasSum (fun n => s10_prod C ν (f n) s) (s10_prod C ν (⋃ n, f n) s) := by
  classical
  simp only [s10_prod, if_pos (hfm _), if_pos (MeasurableSet.iUnion hfm)]
  have e : ∫⁻ y, ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' ⋃ i, f i) s) ∂ν =
      ∑' i, ∫⁻ y, ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' f i) s) ∂ν := by
    simp_rw [s10_sec_union hC s f hfm hdisj]
    exact lintegral_tsum fun i =>
      (ENNReal.measurable_ofReal.comp (s10_sec_meas (Y := Y) hC s _ (hfm i))).aemeasurable
  have hfin : ∑' i, ∫⁻ y, ENNReal.ofReal (C ((fun x => (x, y)) ⁻¹' f i) s) ∂ν ≠ ⊤ := by
    rw [← e]
    exact ne_top_of_le_ne_top (measure_ne_top ν _) (s10_lint_le hC ν s (MeasurableSet.iUnion hfm))
  rw [e, ENNReal.tsum_toReal_eq (fun i => ne_top_of_le_ne_top hfin (ENNReal.le_tsum i))]
  exact (ENNReal.summable_toReal hfin).hasSum

end ProdEVM

/-- A sum of two products is an EVM. -/
private lemma s10_prod2_evm {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {C₁ C₂ : Set X → S → ℝ}
    (h₁ : IsEVM (effects S) 1 (gptEval S) C₁) (h₂ : IsEVM (effects S) 1 (gptEval S) C₂)
    (ν₁ ν₂ : Measure Y) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (hν : (ν₁ Set.univ).toReal + (ν₂ Set.univ).toReal = 1) :
    IsEVM (effects S) 1 (gptEval S) (s10_prod C₁ ν₁ + s10_prod C₂ ν₂) := by
  classical
  refine ⟨fun Z hZ => ⟨?_, fun s => ?_, fun s => ?_⟩, fun Z hZ => ?_, ?_, ?_⟩
  · intro s t r θ h0 h1 hr
    simp only [Pi.add_apply]
    rw [s10_prod_affine h₁ ν₁ hZ s t r θ h0 h1 hr, s10_prod_affine h₂ ν₂ hZ s t r θ h0 h1 hr]
    ring
  · simp only [Pi.add_apply, Pi.zero_apply]
    exact add_nonneg (s10_prod_le h₁ ν₁ Z s).1 (s10_prod_le h₂ ν₂ Z s).1
  · simp only [Pi.add_apply, Pi.one_apply]
    rw [← hν]
    exact add_le_add (s10_prod_le h₁ ν₁ Z s).2 (s10_prod_le h₂ ν₂ Z s).2
  · simp only [Pi.add_apply, s10_prod, if_neg hZ, add_zero]
  · rw [Pi.add_apply, ← Set.univ_prod_univ, s10_prod_rect h₁ ν₁ MeasurableSet.univ
      MeasurableSet.univ, s10_prod_rect h₂ ν₂ MeasurableSet.univ MeasurableSet.univ, h₁.2.2.1,
      h₂.2.2.1, ← add_smul, hν, one_smul]
  · intro f hfm hdisj s
    simp only [gptEval, Pi.add_apply]
    exact (s10_prod_sum h₁ ν₁ f hfm hdisj s).add (s10_prod_sum h₂ ν₂ f hfm hdisj s)

/-- (iii) ⇒ (i): uniqueness of the joint measurement with a nontrivial coin forces
extremality. -/
private lemma s10_extreme_of_coin {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {X : Type*} [MeasurableSpace X] (A : Set X → S → ℝ)
    (hA : A ∈ EVMs (effects S) 1 (gptEval S) X) {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (W : Set Y) (hW : MeasurableSet W)
    (hW0 : 0 < μ W) (hW1 : μ W < 1)
    (huniq : (JMevm (effects S) 1 (gptEval S) A (coinEVM (1 : S → ℝ) μ)).Subsingleton) :
    A ∈ Set.extremePoints ℝ (EVMs (effects S) 1 (gptEval S) X) := by
  classical
  refine ⟨hA, fun C₁ hC₁ C₂ hC₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hAeq⟩ := hseg
  set m : ℝ := (μ W).toReal with hm
  have hm0 : 0 < m := ENNReal.toReal_pos hW0.ne' (measure_ne_top μ W)
  have hm1 : m < 1 := by
    have : μ W < ENNReal.ofReal 1 := by simpa using hW1
    rw [hm]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top μ W) ENNReal.ofReal_ne_top).mpr this |>.trans_eq
      (by simp)
  have hWc : (μ Wᶜ).toReal = 1 - m := by
    rw [prob_compl_eq_one_sub hW, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
    simp [hm]
  set t : ℝ := min a b / 2 with ht
  have ht0 : 0 < t := by have := lt_min ha hb; rw [ht]; linarith
  have hta : t < a := by have := min_le_left a b; rw [ht]; linarith
  have htb : t < b := by have := min_le_right a b; rw [ht]; linarith
  set α : ℝ := a + t * (1 - m) with hα
  set β : ℝ := a - t * m with hβ
  have hα0 : 0 ≤ α := by rw [hα]; nlinarith
  have hα1 : α ≤ 1 := by rw [hα]; nlinarith
  have hβ0 : 0 ≤ β := by rw [hβ]; nlinarith
  have hβ1 : β ≤ 1 := by rw [hβ]; nlinarith
  have hα0' : 0 ≤ 1 - α := by linarith
  have hβ0' : 0 ≤ 1 - β := by linarith
  let ν₁ : Measure Y := α.toNNReal • μ.restrict W + β.toNNReal • μ.restrict Wᶜ
  let ν₂ : Measure Y := (1 - α).toNNReal • μ.restrict W + (1 - β).toNNReal • μ.restrict Wᶜ
  have hν₁ : ∀ V, MeasurableSet V →
      (ν₁ V).toReal = α * (μ (V ∩ W)).toReal + β * (μ (V ∩ Wᶜ)).toReal := by
    intro V hV
    simp only [ν₁, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply hV]
    rw [ENNReal.toReal_add (by simp [ENNReal.mul_eq_top, measure_ne_top])
      (by simp [ENNReal.mul_eq_top, measure_ne_top])]
    simp [ENNReal.toReal_mul, Real.coe_toNNReal _ hα0, Real.coe_toNNReal _ hβ0]
  have hν₂ : ∀ V, MeasurableSet V →
      (ν₂ V).toReal = (1 - α) * (μ (V ∩ W)).toReal + (1 - β) * (μ (V ∩ Wᶜ)).toReal := by
    intro V hV
    simp only [ν₂, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply hV]
    rw [ENNReal.toReal_add (by simp [ENNReal.mul_eq_top, measure_ne_top])
      (by simp [ENNReal.mul_eq_top, measure_ne_top])]
    simp [ENNReal.toReal_mul, Real.coe_toNNReal _ hα0', Real.coe_toNNReal _ hβ0']
  have hsplit : ∀ V, MeasurableSet V →
      (μ (V ∩ W)).toReal + (μ (V ∩ Wᶜ)).toReal = (μ V).toReal := by
    intro V hV
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ← Set.diff_eq,
      measure_inter_add_diff V hW]
  have hν₁u : (ν₁ Set.univ).toReal = a := by
    rw [hν₁ _ MeasurableSet.univ, Set.univ_inter, Set.univ_inter, hWc, hα, hβ]; ring
  have hν₂u : (ν₂ Set.univ).toReal = b := by
    rw [hν₂ _ MeasurableSet.univ, Set.univ_inter, Set.univ_inter, hWc, hα, hβ]; linarith
  -- the two joint measurements
  let D : Set (X × Y) → S → ℝ := s10_prod C₁ ν₁ + s10_prod C₂ ν₂
  let P : Set (X × Y) → S → ℝ := s10_prod A μ + s10_prod A (0 : Measure Y)
  have hD : D ∈ JMevm (effects S) 1 (gptEval S) A (coinEVM (1 : S → ℝ) μ) := by
    refine ⟨s10_prod2_evm hC₁ hC₂ ν₁ ν₂ (by rw [hν₁u, hν₂u, hab]), fun U hU => ?_, fun V hV => ?_⟩
    · simp only [D, Pi.add_apply]
      rw [s10_prod_rect hC₁ ν₁ hU MeasurableSet.univ, s10_prod_rect hC₂ ν₂ hU MeasurableSet.univ,
        hν₁u, hν₂u, ← hAeq]
      rfl
    · simp only [D, Pi.add_apply]
      rw [s10_prod_rect hC₁ ν₁ MeasurableSet.univ hV, s10_prod_rect hC₂ ν₂ MeasurableSet.univ hV,
        hC₁.2.2.1, hC₂.2.2.1, ← add_smul, hν₁ V hV, hν₂ V hV]
      simp only [coinEVM, if_pos hV]
      rw [← hsplit V hV]
      congr 1
      ring
  have hP : P ∈ JMevm (effects S) 1 (gptEval S) A (coinEVM (1 : S → ℝ) μ) := by
    refine ⟨s10_prod2_evm hA hA μ 0 (by simp), fun U hU => ?_, fun V hV => ?_⟩
    · simp only [P, Pi.add_apply]
      rw [s10_prod_rect hA μ hU MeasurableSet.univ, s10_prod_rect hA 0 hU MeasurableSet.univ]
      simp
    · simp only [P, Pi.add_apply]
      rw [s10_prod_rect hA μ MeasurableSet.univ hV, s10_prod_rect hA 0 MeasurableSet.univ hV,
        hA.2.2.1]
      simp [coinEVM, if_pos hV]
  have hDP : D = P := huniq hD hP
  -- compare on `U × W`
  have hC : ∀ U, MeasurableSet U → C₁ U = C₂ U := by
    intro U hU
    have h := congrFun hDP (U ×ˢ W)
    simp only [D, P, Pi.add_apply] at h
    rw [s10_prod_rect hC₁ ν₁ hU hW, s10_prod_rect hC₂ ν₂ hU hW, s10_prod_rect hA μ hU hW,
      s10_prod_rect hA 0 hU hW, hν₁ W hW, hν₂ W hW] at h
    simp only [Set.inter_self, Set.inter_compl_self, measure_empty, ENNReal.toReal_zero,
      mul_zero, add_zero, Measure.coe_zero, Pi.zero_apply, zero_smul] at h
    rw [← hm] at h
    funext s
    have hs := congrFun h s
    have hAs := congrFun (congrFun hAeq U) s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs hAs
    rw [← hAs] at hs
    have key : m * (α - a) * (C₁ U s - C₂ U s) = 0 := by
      have hb' : b = 1 - a := by linarith
      rw [hb'] at hs
      linear_combination hs
    have hne : m * (α - a) ≠ 0 := by
      have : α - a = t * (1 - m) := by rw [hα]; ring
      rw [this]
      have : 0 < 1 - m := by linarith
      positivity
    have := (mul_eq_zero.mp key).resolve_left hne
    linarith
  have hC12 : C₁ = C₂ := by
    funext U
    by_cases hU : MeasurableSet U
    · exact hC U hU
    · rw [hC₁.2.1 U hU, hC₂.2.1 U hU]
  rw [← hAeq, ← hC12, ← add_smul, hab, one_smul]

theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type u} [MeasurableSpace X] (A : Set X → Sys.S → ℝ)
    (hA : A ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) X) :
    (A ∈ Set.extremePoints ℝ (EVMs (effects Sys.S) 1 (gptEval Sys.S) X) ↔
        ∀ (Y : Type u) [MeasurableSpace Y] (B : Set Y → Sys.S → ℝ), B ∈ EVMs (effects Sys.S) 1 (gptEval Sys.S) Y →
          (JMevm (effects Sys.S) 1 (gptEval Sys.S) A B).Subsingleton) ∧
      (A ∈ Set.extremePoints ℝ (EVMs (effects Sys.S) 1 (gptEval Sys.S) X) ↔
        ∃ (Y : Type u) (_ : MeasurableSpace Y) (μ : MeasureTheory.Measure Y),
          MeasureTheory.IsProbabilityMeasure μ ∧
          (∃ W, MeasurableSet W ∧ 0 < μ W ∧ μ W < 1) ∧
          (JMevm (effects Sys.S) 1 (gptEval Sys.S) A (coinEVM (1 : Sys.S → ℝ) μ)).Subsingleton) := by
  classical
  -- a fair coin on `ULift Bool`
  let Y₀ : Type u := ULift.{u} Bool
  letI m₀ : MeasurableSpace Y₀ := ⊤
  let μ₀ : Measure Y₀ := (2⁻¹ : ENNReal) • Measure.dirac (ULift.up true) +
    (2⁻¹ : ENNReal) • Measure.dirac (ULift.up false)
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  have hWm : MeasurableSet ({ULift.up true} : Set Y₀) := MeasurableSpace.measurableSet_top
  have hW : μ₀ {ULift.up true} = 2⁻¹ := by
    have hne : (ULift.up false : Y₀) ≠ ULift.up true := by
      intro h; exact Bool.false_ne_true (congrArg ULift.down h)
    simp [μ₀, Measure.dirac_apply' _ hWm, Pi.single_apply, hne]
  have hW0 : 0 < μ₀ {ULift.up true} := by rw [hW]; exact ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  have hW1 : μ₀ {ULift.up true} < 1 := by rw [hW]; exact ENNReal.inv_lt_one.mpr (by norm_num)
  have hcoin := s10_coin_evm (S := Sys.S) μ₀
  refine ⟨⟨fun hext Y _ B hB => s10_unique_of_extreme A hext B hB, fun h => ?_⟩,
    ⟨fun hext => ?_, fun ⟨Y, mY, μ, hμ, ⟨W, hWm', hW0', hW1'⟩, huniq⟩ => ?_⟩⟩
  · exact s10_extreme_of_coin A hA μ₀ {ULift.up true} hWm hW0 hW1 (@h Y₀ m₀ _ hcoin)
  · exact ⟨Y₀, m₀, μ₀, hμ₀, ⟨{ULift.up true}, hWm, hW0, hW1⟩,
      s10_unique_of_extreme A hext _ hcoin⟩
  · have := hμ
    exact s10_extreme_of_coin A hA μ W hWm' hW0' hW1' huniq
