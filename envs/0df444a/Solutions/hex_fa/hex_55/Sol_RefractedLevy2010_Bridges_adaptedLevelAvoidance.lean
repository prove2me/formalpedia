-- Prove2me | solution 1 for RefractedLevy2010.Bridges.adaptedLevelAvoidance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:27:19.238949+00:00
-- url     : https://prove2.me/submissions/1fb4484f-5bab-4100-955a-f72c6e6b01a2

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_78.hex_7f.Thm_RefractedLevy2010_Bridges_contactTranslation
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010 AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (δ b x : ℝ)
    (hBad : ¬ Tendsto (fun h : ℝ => P {ω | |X.X h.toNNReal ω| ≤ δ*h})
      (𝓝[>] 0) (𝓝 1))
    (C : ℝ → Ω → ℝ) (hC : Measurable (Function.uncurry C))
    (hCa : ∀ t : ℝ, Measurable[𝓕 t.toNNReal] (C t))
    (hCb : ∀ ω t s, 0 ≤ t → t ≤ s → 0 ≤ C s ω-C t ω ∧ C s ω-C t ω ≤ δ*(s-t)) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      x + X.X t.toNNReal ω-C t ω ≠ b := by
  letI := X.isProbability
  let μ : Measure (ℝ × Ω) := volume.prod P
  let F : ℝ → Ω → ℝ := fun t ω => x + X.X t.toNNReal ω-C t ω
  have hX := rightContinuous_measurable_sections_joint_evaluation X.X
    (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hF : Measurable (Function.uncurry F) :=
    (measurable_const.add (hX.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))).sub hC
  let A (T : ℕ) : Set (ℝ × Ω) := {z | z.1 ∈ Icc 0 (T : ℝ) ∧ F z.1 z.2 = b}
  have hA (T : ℕ) : MeasurableSet (A T) :=
    (measurable_fst measurableSet_Icc).inter (measurableSet_eq_fun hF measurable_const)
  have hzero (T : ℕ) : μ (A T) = 0 := by
    let M := μ (A T)
    have hMfin : M ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono (show A T ⊆ Icc 0 (T : ℝ) ×ˢ (univ : Set Ω)
        from fun z hz => ⟨hz.1,mem_univ _⟩))
      change (volume.prod P) (Icc 0 (T : ℝ) ×ˢ (univ : Set Ω)) ≠ ⊤
      rw [Measure.prod_prod,measure_univ,mul_one]
      exact measure_Icc_lt_top.ne
    by_contra hM
    have hM' : 0 < M := pos_iff_ne_zero.mpr hM
    let Q (h : ℝ) := P {ω | |X.X h.toNNReal ω| ≤ δ*h}
    let B (h : ℝ) := A T ∩ (fun z : ℝ × Ω => (z.1+h,z.2)) ⁻¹' A T
    have hBm (h : ℝ) : MeasurableSet (B h) :=
      (hA T).inter ((hA T).preimage ((measurable_fst.add measurable_const).prodMk measurable_snd))
    have hL : Tendsto (fun h : ℝ => μ (B h)) (𝓝[>] 0) (𝓝 M) :=
      tendsto_nhdsWithin_of_tendsto_nhds (RefractedLevy2010.Bridges.contactTranslation P (A T)
        (hA T) (T : ℝ) (fun _ hz => hz.1))
    have hBnd (h : ℝ) (hh : 0 < h) : μ (B h) ≤ M * Q h := by
      rw [show μ (B h) = ∫⁻ t, P ((fun ω => (t,ω)) ⁻¹' B h) by exact Measure.prod_apply (hBm h)]
      rw [show M = ∫⁻ t, P ((fun ω => (t,ω)) ⁻¹' A T) by exact Measure.prod_apply (hA T)]
      rw [← lintegral_mul_const _ (measurable_measure_prodMk_left (hA T))]
      apply lintegral_mono
      intro t
      by_cases ht : t ∈ Icc 0 (T : ℝ)
      · let s := t.toNNReal
        let u := (t+h).toNNReal
        have htu : s ≤ u := Real.toNNReal_mono (le_add_of_nonneg_right hh.le)
        have hsub : u-s = h.toNNReal := by
          apply NNReal.eq
          rw [NNReal.coe_sub htu,Real.coe_toNNReal _ (ht.1.trans (le_add_of_nonneg_right hh.le)),
            Real.coe_toNNReal _ ht.1,Real.coe_toNNReal _ hh.le,add_sub_cancel_left]
        let E : Set Ω := {ω | F t ω = b}
        let D : Set Ω := {ω | |X.X u ω-X.X s ω| ≤ δ*h}
        have hEm : MeasurableSet[𝓕 s] E :=
          measurableSet_eq_fun ((measurable_const.add (X.adapted s)).sub (hCa t)) measurable_const
        have hDme : MeasurableSet (Icc (-(δ*h)) (δ*h)) := measurableSet_Icc
        have hDe : D = (fun ω => X.X u ω-X.X s ω) ⁻¹' Icc (-(δ*h)) (δ*h) := by
          ext ω
          simp [D,abs_le]
        have hDm : MeasurableSet[MeasurableSpace.comap (fun ω => X.X u ω-X.X s ω)
          (inferInstance : MeasurableSpace ℝ)] D := by rw [hDe]; exact ⟨_,hDme,rfl⟩
        have hMul : P (D ∩ E) = P D * P E :=
          (Indep_iff _ _ _).1 (X.indepIncrements s u htu) D E hDm hEm
        have hQ : P D = Q h := by
          have hhLaw := X.stationaryIncrements s u htu
          rw [hDe,← Measure.map_apply_of_aemeasurable hhLaw.aemeasurable_fst hDme,
            hhLaw.map_eq,Measure.map_apply_of_aemeasurable hhLaw.aemeasurable_snd hDme,hsub]
          congr 1
          ext ω
          simp [Q,abs_le]
        have hAeq : Prod.mk t ⁻¹' A T = E := by ext ω; exact ⟨fun h => h.2,fun h => ⟨ht,h⟩⟩
        change P ((fun ω => (t,ω)) ⁻¹' B h) ≤ P (Prod.mk t ⁻¹' A T) * Q h
        rw [hAeq, mul_comm (P E),← hQ,← hMul]
        apply measure_mono
        intro ω hω
        have h0 : F t ω = b := hω.1.2
        have h1 : F (t+h) ω = b := hω.2.2
        have heq : X.X u ω-X.X s ω = C (t+h) ω-C t ω := by
          dsimp [F] at h0 h1
          dsimp [u,s]
          linarith
        have hhC := hCb ω t (t+h) ht.1 (le_add_of_nonneg_right hh.le)
        exact ⟨by simpa only [D,mem_setOf_eq,heq,abs_of_nonneg hhC.1,add_sub_cancel_left] using hhC.2,h0⟩
      · have hBt : (fun ω => (t,ω)) ⁻¹' B h = ∅ := by
          ext ω
          exact ⟨fun hw => (ht hw.1.1).elim,False.elim⟩
        simp [hBt]
    apply hBad
    apply tendsto_order.2
    constructor
    · intro a ha
      have ha' : M*a < M := by simpa only [mul_one] using ENNReal.mul_lt_mul_right hM'.ne' hMfin ha
      filter_upwards [hL.eventually (lt_mem_nhds ha'),self_mem_nhdsWithin] with h hh hh0
      by_contra hh'
      have hhQ : M*Q h ≤ M*a := by gcongr; exact le_of_not_gt hh'
      exact (not_lt_of_ge ((hBnd h hh0).trans hhQ)) hh
    · intro a ha
      exact Eventually.of_forall fun _ => ((measure_mono (subset_univ _) : Q _ ≤ P univ).trans_eq measure_univ).trans_lt ha
  have hAe (T : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume, (t,ω) ∉ A T := by
    have H := hzero T
    rw [show μ (A T) = ∫⁻ ω, volume ((fun t => (t,ω)) ⁻¹' A T) ∂P by
      exact Measure.prod_apply_symm (hA T),
      lintegral_eq_zero_iff (measurable_measure_prodMk_right (hA T))] at H
    refine H.mono fun ω hω => ?_
    apply ae_iff.mpr
    have eq : {a : ℝ | ¬ (a,ω) ∉ A T} = (fun a : ℝ => (a,ω)) ⁻¹' A T := by
      ext a
      change (¬¬ (a,ω) ∈ A T) ↔ (a,ω) ∈ A T
      exact not_not
    rw [eq]
    exact hω
  filter_upwards [ae_all_iff.mpr hAe] with ω hω
  have hω' : ∀ᵐ t ∂volume, ∀ T : ℕ, (t,ω) ∉ A T := ae_all_iff.mpr hω
  filter_upwards [ae_mono Measure.restrict_le_self hω',ae_restrict_mem measurableSet_Ioi
    (μ := volume) (s := Ioi (0 : ℝ))] with t ht ht0 he
  obtain ⟨T,hT⟩ := exists_nat_ge t
  exact ht T ⟨⟨le_of_lt ht0,hT⟩,he⟩
