-- Prove2me | solution 1 for Kyprianou.Ch07.realIidFirstEntryDiscountedRewardResolutionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:44:07.298505+00:00
-- url     : https://prove2.me/submissions/e0c9e565-1a86-48a3-8d72-40496afe6e17

import Theorems.hex_7a.hex_78.Thm_Kyprianou_Ch07_canonicalIidFirstEntryResolventDecompositionV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (B : Set ℝ) (hB : MeasurableSet B)
    (f : ℝ → ℝ) (hf : Measurable f) (L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ z, 0 ≤ f z ∧ f z ≤ L)
    (hS : ∀ z ∉ B, f z = 0) (y r : ℝ) (hr0 : 0 ≤ r) (hr : r < 1) :
    let P := Measure.infinitePi (fun _ : ℕ => M)
    let X (n : ℕ) (w : ℕ → ℝ) := ∑ i ∈ Finset.range n,w i
    let T (n : ℕ) := {w | ∀ j ≤ n, y+X j w ∉ B}
    let G (z : ℝ) :=
      ∑' n : ℕ, r^n * ∫ v : Fin n → ℝ, f (z+∑ i,v i) ∂(Measure.pi fun _ => M)
    let V := ∑' n : ℕ, r^n * ∫ w in T n, f (X n w) ∂P
    ∃ κ : Measure ℝ, κ univ ≤ 1 ∧ κ Bᶜ = 0 ∧
      Integrable G κ ∧ Integrable (fun z => G (z-y)) κ ∧
      G y = ∫ z, G z ∂κ ∧ G 0 = V + ∫ z, G (z-y) ∂κ := by
  have discountedBoundedPositiveLIntegralEqualsOfRealV1
      (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)]
      (P : ∀ n, Measure (Ω n)) (hP : ∀ n, P n Set.univ ≤ 1)
      (f : ∀ n, Ω n → ℝ) (hf : ∀ n, Measurable (f n))
      (B r : ℝ) (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hr : r < 1)
      (h : ∀ n ω, 0 ≤ f n ω ∧ f n ω ≤ B) :
      let e (n : ℕ) := ∫ ω, f n ω ∂P n
      (∑' n, ENNReal.ofReal r ^ n * ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P n) =
        ENNReal.ofReal (∑' n, r^n * e n) ∧
        0 ≤ (∑' n, r^n * e n) ∧ (∑' n, r^n * e n) ≤ B/(1-r) := by
    let e (n : ℕ) := ∫ ω, f n ω ∂P n
    have hIf (n : ℕ) : Integrable (f n) (P n) := by
      letI : IsFiniteMeasure (P n) := ⟨(hP n).trans_lt ENNReal.one_lt_top⟩
      refine (integrable_const (μ := P n) B).mono' (hf n).aestronglyMeasurable ?_
      exact Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (h n w).1]; exact (h n w).2
    have he0 (n : ℕ) : 0 ≤ e n := integral_nonneg fun _ => (h n _).1
    have heB (n : ℕ) : e n ≤ B := by
      letI : IsFiniteMeasure (P n) := ⟨(hP n).trans_lt ENNReal.one_lt_top⟩
      have hg : (P n).real univ ≤ 1 := by
        simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top (hP n)
      calc
        _ ≤ ∫ w, B ∂P n :=
          integral_mono (hIf n) (integrable_const _) (fun _ => (h n _).2)
        _ = (P n).real univ * B := by rw [integral_const,smul_eq_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_right hg hB).trans_eq (one_mul _)
    have hs (n : ℕ) : 0 ≤ r^n*e n := mul_nonneg (pow_nonneg hr0 _) (he0 n)
    have hComp (n : ℕ) : r^n*e n ≤ r^n*B :=
      mul_le_mul_of_nonneg_left (heB n) (pow_nonneg hr0 _)
    have hGeom := (hasSum_geometric_of_lt_one hr0 hr).summable.mul_right B
    have hSum := Summable.of_nonneg_of_le hs hComp hGeom
    refine ⟨?_,tsum_nonneg hs,?_⟩
    · rw [ENNReal.ofReal_tsum_of_nonneg hs hSum]
      apply tsum_congr
      intro n
      rw [← ENNReal.ofReal_pow hr0,← ofReal_integral_eq_lintegral_ofReal (hIf n)
        (Eventually.of_forall fun _ => (h n _).1),← ENNReal.ofReal_mul (pow_nonneg hr0 _)]
    · calc
        _ ≤ ∑' n, r^n*B := hSum.tsum_le_tsum hComp hGeom
        _ = _ := by rw [tsum_mul_right,tsum_geometric_of_lt_one hr0 hr,div_eq_mul_inv,mul_comm]

  let P := Measure.infinitePi (fun _ : ℕ => M)
  let X (n : ℕ) (w : ℕ → ℝ) := ∑ i ∈ Finset.range n,w i
  let T (n : ℕ) := {w | ∀ j ≤ n, y+X j w ∉ B}
  let G₀ (u : ℝ → ℝ) (z : ℝ) :=
    ∑' n : ℕ, r^n * ∫ v : Fin n → ℝ, u (z+∑ i,v i) ∂(Measure.pi fun _ => M)
  let G₁ (u : ℝ → ℝ) (z : ℝ) :=
    ∑' n : ℕ, ENNReal.ofReal r ^ n *
      ∫⁻ v : Fin n → ℝ, ENNReal.ofReal (u (z+∑ i,v i)) ∂(Measure.pi fun _ => M)
  let V := ∑' n : ℕ, r^n * ∫ w in T n, f (X n w) ∂P
  have hX (n : ℕ) : Measurable (X n) := Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hT (n : ℕ) : MeasurableSet (T n) := by
    have he : T n = ⋂ j : Fin (n+1), (fun w => y+X j w) ⁻¹' Bᶜ := by
      ext w
      simp only [T,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_preimage,Set.mem_compl_iff]
      exact ⟨fun h i => h i (Nat.le_of_lt_succ i.isLt),fun h i hi => h ⟨i,Nat.lt_succ_of_le hi⟩⟩
    rw [he]
    exact MeasurableSet.iInter fun j => hB.compl.preimage (measurable_const.add (hX j))
  have hMap (u : ℝ → ℝ) (hu : Measurable u) : Measurable (G₁ u) := by
    apply Measurable.tsum
    intro n
    apply measurable_const.mul
    have hU : Measurable (fun p : ℝ × (Fin n → ℝ) => ENNReal.ofReal (u (p.1+∑ i,p.2 i))) :=
      ENNReal.measurable_ofReal.comp (hu.comp (measurable_fst.add (Finset.measurable_sum _ fun i _ =>
        (measurable_pi_apply i).comp measurable_snd)))
    exact hU.lintegral_prod_right'
  have hEq (u : ℝ → ℝ) (hu : Measurable u) (hU : ∀ z, 0 ≤ u z ∧ u z ≤ L) (z : ℝ) :
      G₁ u z = ENNReal.ofReal (G₀ u z) ∧ 0 ≤ G₀ u z ∧ G₀ u z ≤ L/(1-r) :=
    discountedBoundedPositiveLIntegralEqualsOfRealV1
      (fun n => Fin n → ℝ) (fun n => Measure.pi (fun _ : Fin n => M)) (fun n => by rw [measure_univ])
      (fun n v => u (z+∑ i,v i)) (fun n => hu.comp (measurable_const.add
        (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))) L r hL hr0 hr
      (fun _ v => hU _)
  have hGm : Measurable (G₀ f) := by
    have he : G₀ f = fun z => (G₁ f z).toReal :=
      funext fun z => by rw [(hEq f hf hF z).1,ENNReal.toReal_ofReal (hEq f hf hF z).2.1]
    rw [he]
    exact ENNReal.measurable_toReal.comp (hMap f hf)
  let F₀ (z : ℝ) := f (z-y)
  have hF₀ : Measurable F₀ := hf.comp (measurable_id.sub_const _)
  have hF₀B (z : ℝ) : 0 ≤ F₀ z ∧ F₀ z ≤ L := hF _
  have hShift (z : ℝ) : G₀ F₀ z = G₀ f (z-y) := by
    dsimp only [G₀,F₀]
    apply tsum_congr
    intro n; congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun v => congrArg f (by ring)
  have hrA : ENNReal.ofReal r ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.le
  obtain ⟨κ,hκ,hκs,hκE⟩ := Kyprianou.Ch07.canonicalIidFirstEntryResolventDecompositionV1 M B hB y
    (ENNReal.ofReal r) hrA
  letI : IsFiniteMeasure κ := ⟨(hκ.trans_lt ENNReal.one_lt_top)⟩
  have hIG (z : ℝ) : 0 ≤ G₀ f z ∧ G₀ f z ≤ L/(1-r) := (hEq f hf hF z).2
  have hI₁ : Integrable (G₀ f) κ := by
    refine (integrable_const (μ := κ) (L/(1-r))).mono' hGm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hIG z).1]; exact (hIG z).2
  have hI₂ : Integrable (fun z => G₀ f (z-y)) κ := by
    refine (integrable_const (μ := κ) (L/(1-r))).mono'
      (hGm.comp (measurable_id.sub_const _)).aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hIG _).1]; exact (hIG _).2
  have hL1 : (∫⁻ z, G₁ f z ∂κ) = ENNReal.ofReal (∫ z, G₀ f z ∂κ) := by
    simp_rw [(hEq f hf hF _).1]
    rw [ofReal_integral_eq_lintegral_ofReal hI₁ (Eventually.of_forall fun z => (hIG z).1)]
  have hL2 : (∫⁻ z, G₁ F₀ z ∂κ) = ENNReal.ofReal (∫ z, G₀ f (z-y) ∂κ) := by
    simp_rw [(hEq F₀ hF₀ hF₀B _).1,hShift]
    rw [ofReal_integral_eq_lintegral_ofReal hI₂ (Eventually.of_forall fun z => (hIG _).1)]
  have hV₀ := discountedBoundedPositiveLIntegralEqualsOfRealV1
    (fun _ => ℕ → ℝ) (fun n => P.restrict (T n))
    (fun n => by rw [Measure.restrict_apply_univ]; exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ)
    (fun n w => f (X n w)) (fun n => hf.comp (hX n)) L r hL hr0 hr (fun n w => hF _)
  have hFzero (n : ℕ) :
      (∫⁻ w in T n, ENNReal.ofReal (f (y+X n w)) ∂P) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hT n)] with w hw
    simp only [hS _ (hw n le_rfl),ENNReal.ofReal_zero,Pi.zero_apply]
  refine ⟨κ,hκ,hκs,hI₁,hI₂,?_,?_⟩
  · have h := hκE (fun z => ENNReal.ofReal (f z)) (ENNReal.measurable_ofReal.comp hf)
    change G₁ f y = (∑' n : ℕ, ENNReal.ofReal r ^ n *
      ∫⁻ w in T n, ENNReal.ofReal (f (y+X n w)) ∂P) + ∫⁻ z, G₁ f z ∂κ at h
    simp only [hFzero,mul_zero,tsum_zero,zero_add,hL1,(hEq f hf hF y).1] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (hIG _).1 (integral_nonneg fun _ => (hIG _).1)).mp h
  · have h := hκE (fun z => ENNReal.ofReal (F₀ z)) (ENNReal.measurable_ofReal.comp hF₀)
    change G₁ F₀ y = (∑' n : ℕ, ENNReal.ofReal r ^ n *
      ∫⁻ w in T n, ENNReal.ofReal (F₀ (y+X n w)) ∂P) + ∫⁻ z, G₁ F₀ z ∂κ at h
    have hf₀ (n : ℕ) (w : ℕ → ℝ) : F₀ (y+X n w)=f (X n w) := by
      dsimp only [F₀]
      congr 1; ring
    simp only [hf₀,hV₀.1,hL2,(hEq F₀ hF₀ hF₀B y).1,hShift,sub_self] at h
    have hj : 0 ≤ ∫ z, G₀ f (z-y) ∂κ := integral_nonneg fun _ => (hIG _).1
    rw [← ENNReal.ofReal_add hV₀.2.1 hj] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (hIG _).1 (add_nonneg hV₀.2.1 hj)).mp h

