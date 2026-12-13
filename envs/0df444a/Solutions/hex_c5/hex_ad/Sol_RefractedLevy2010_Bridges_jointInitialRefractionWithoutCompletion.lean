-- Prove2me | solution 1 for RefractedLevy2010.Bridges.jointInitialRefractionWithoutCompletion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:44:36.961856+00:00
-- url     : https://prove2.me/submissions/f44249d6-4b53-402a-9ab2-35ea5f095f80

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_b0.hex_59.Thm_RefractedLevy2010_Bridges_orderedInitialComparison
import Theorems.hex_13.hex_e8.Thm_RefractedLevy2010_Bridges_rationalSolutionExtension
import Theorems.hex_86.hex_ef.Thm_RefractedLevy2010_Bridges_rationalSupJointMeasurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Filter Set RefractedLevy2010 AvramDividend.Classical
open scoped NNReal Topology ENNReal
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b : ℝ) (hδ : 0 ≤ δ)
    (hR : ∀ q : ℚ, ∃ U : ℝ≥0 → Ω → ℝ, Regular U ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, U t ω = (q : ℝ)+X.X t ω -
        δ*(∫ s in (0 : ℝ)..(t : ℝ), if b < U s.toNNReal ω then (1 : ℝ) else 0))) :
    ∃ U : ℝ → ℝ≥0 → Ω → ℝ, Measurable (fun p : ℝ × ℝ≥0 × Ω => U p.1 p.2.1 p.2.2) ∧
      (∀ᵐ ω ∂P, ∀ (x : ℝ) (t : ℝ≥0), U x t ω = x+X.X t ω -
        δ*(∫ y in (0 : ℝ)..(t : ℝ), if b < U x y.toNNReal ω then (1 : ℝ) else 0)) := by
  classical
  choose V hV using hR
  let G₀ : Set Ω := {ω | ∀ (q : ℚ) (t : ℝ≥0), V q t ω = (q : ℝ)+X.X t ω -
    δ*(∫ y in (0 : ℝ)..(t : ℝ), if b < V q y.toNNReal ω then (1 : ℝ) else 0)}
  have hG₀ae : ∀ᵐ ω ∂P, ω ∈ G₀ :=
    ae_all_iff.mpr fun q => (hV q).2
  obtain ⟨B,hB,hBm,hB0⟩ := exists_measurable_superset_of_null (ae_iff.mp hG₀ae)
  let G := Bᶜ
  have hGm : MeasurableSet G := hBm.compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.mpr (by simpa [G] using hB0)
  have hGood : G ⊆ G₀ := by
    intro ω hω
    by_contra! H
    exact hω (hB H)
  let f (q : ℚ) (p : ℝ≥0 × Ω) := if p.2 ∈ G then V q p.1 p.2 else (q : ℝ)+X.X p.1 p.2
  have hX := rightContinuous_measurable_sections_joint_evaluation X.X
    (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hFm (q : ℚ) : Measurable (f q) :=
    ((hV q).1.1).ite (hGm.preimage measurable_snd) (measurable_const.add hX)
  let rate (z : ℝ) : ℝ := if b < z then 1 else 0
  have hrate : Monotone rate := by
    intro y z hyz
    by_cases hb : b < y
    · simp [rate,hb,hb.trans_le hyz]
    · simp [rate,hb]; split_ifs <;> norm_num
  have hrm : Measurable rate := measurable_const.ite
    (measurableSet_lt measurable_const measurable_id) measurable_const
  have hrv (ω : Ω) (q : ℚ) : Measurable (fun y : ℝ => rate (V q y.toNNReal ω)) :=
    hrm.comp ((hV q).1.1.comp (measurable_real_toNNReal.prodMk measurable_const))
  have hri (ω : Ω) (q : ℚ) (l u : ℝ) :
      IntervalIntegrable (fun y : ℝ => rate (V q y.toNNReal ω)) volume l u :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (hrv ω q).aestronglyMeasurable
      (Eventually.of_forall fun y => by dsimp [rate]; split_ifs <;> norm_num)
  have hbnd (p : ℝ≥0 × Ω) (q : ℚ) :
      (q : ℝ)+X.X p.1 p.2-δ*p.1 ≤ f q p ∧ f q p ≤ (q : ℝ)+X.X p.1 p.2 := by
    by_cases hw : p.2 ∈ G
    · rw [show f q p = V q p.1 p.2 from if_pos hw]
      have eq : V q p.1 p.2 = (q : ℝ)+X.X p.1 p.2 -
          δ*(∫ y in (0 : ℝ)..(p.1 : ℝ), rate (V q y.toNNReal p.2)) := hGood hw q p.1
      have hL : 0 ≤ ∫ y in (0 : ℝ)..(p.1 : ℝ), rate (V q y.toNNReal p.2) :=
        intervalIntegral.integral_nonneg p.1.coe_nonneg (fun y _ => by dsimp [rate]; split_ifs <;> norm_num)
      have hU : (∫ y in (0 : ℝ)..(p.1 : ℝ), rate (V q y.toNNReal p.2)) ≤ (p.1 : ℝ) := by
        have H := intervalIntegral.integral_mono_on p.1.coe_nonneg (hri p.2 q 0 (p.1 : ℝ))
          (intervalIntegrable_const (c := (1 : ℝ))) (fun y _ => by dsimp [rate]; split_ifs <;> norm_num)
        simpa using H
      rw [eq]
      exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left hU hδ) _,sub_le_self _ (mul_nonneg hδ hL)⟩
    · rw [show f q p = (q : ℝ)+X.X p.1 p.2 from if_neg hw]
      exact ⟨sub_le_self _ (mul_nonneg hδ p.1.coe_nonneg),le_rfl⟩
  let U (x : ℝ) (t : ℝ≥0) (ω : Ω) := sSup {z | ∃ q : ℚ, (q : ℝ) < x ∧ f q (t,ω) = z}
  refine ⟨U,RefractedLevy2010.Bridges.rationalSupJointMeasurable f hFm (Function.uncurry X.X)
    hX (fun p => δ*(p.1 : ℝ)) (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)) hbnd,?_⟩
  filter_upwards [hGae] with ω hω
  intro x t
  let W (q : ℚ) (s : ℝ) := V q s.toNNReal ω
  let F (s : ℝ) := X.X s.toNNReal ω
  have hWm (q : ℚ) : Measurable (W q) :=
    (hV q).1.1.comp (measurable_real_toNNReal.prodMk measurable_const)
  have hWe (q : ℚ) (s : ℝ) (hs : 0 ≤ s) : W q s = (q : ℝ)+F s -
      δ * ∫ y in (0 : ℝ)..s, rate (W q y) := by
    simpa only [W,F,rate,Real.coe_toNNReal _ hs] using hGood hω q s.toNNReal
  have hWmon (s : ℝ) (hs : 0 ≤ s) : Monotone (fun q => W q s) := by
    intro q r hqr
    have hs' := RefractedLevy2010.Bridges.orderedInitialComparison F (W q) (W r) rate hrate
      q r δ s hδ hs (by exact_mod_cast hqr)
      (hri ω q) (hri ω r) (fun a ha => hWe q a ha.1) (fun a ha => hWe r a ha.1) s ⟨hs,le_rfl⟩
    exact sub_nonneg.mp hs'.1
  have hFull := (RefractedLevy2010.Bridges.rationalSolutionExtension F W hWm δ b hδ
    hWe hWmon x).2 (t : ℝ) t.coe_nonneg
  have hmap (s : ℝ) (hs : 0 ≤ s) :
      (if 0 ≤ s then sSup {z : ℝ | ∃ q : ℚ, (q : ℝ) < x ∧ W q s = z} else 0) =
      U x s.toNNReal ω := by simp [U,W,f,hω,hs]
  dsimp only at hFull
  rw [hmap _ t.coe_nonneg, Real.toNNReal_coe] at hFull
  rw [hFull]
  simp only [F,Real.toNNReal_coe]
  congr 1
  congr 1
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le t.coe_nonneg] at hy
  dsimp only
  exact congrArg rate (hmap y hy.1)
