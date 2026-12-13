-- Prove2me | solution 1 for RefractedLevy2010.Bridges.extendedStoppedFutureProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:10:29.347487+00:00
-- url     : https://prove2.me/submissions/85d78243-5b46-480b-88b3-24a0209e535a

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_61.hex_93.Thm_AvramDividend_Classical_levy_strongMarkov_shiftedPath_indep_stoppedEvent
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section

theorem solution {Ω H : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (T : Ω → ℝ≥0∞) (hT : IsStoppingTime 𝓕 T)
    (A : Set Ω) (hA : MeasurableSet[hT.measurableSpace] A) (hAF : ∀ ω ∈ A, T ω < ∞)
    (B : Ω → H) (hB : Measurable[hT.measurableSpace] B) :
    Measure.map (fun ω => (B ω,fun t : ℝ≥0 =>
      X.X ((T ω).toNNReal+t) ω-X.X (T ω).toNNReal ω)) (P.restrict A) =
      (Measure.map B (P.restrict A)).prod (Measure.map (fun ω => fun t : ℝ≥0 => X.X t ω) P) := by
  classical
  letI := X.isProbability
  have hAm : MeasurableSet A := hT.measurableSpace_le _ hA
  have hBm : Measurable B := hB.mono hT.measurableSpace_le le_rfl
  have hTm : Measurable T := hT.measurable.mono hT.measurableSpace_le le_rfl
  let Z (ω : Ω) (t : ℝ≥0) := X.X t ω
  let Y (τ : Ω → ℝ≥0) (ω : Ω) (t : ℝ≥0) := X.X (τ ω+t) ω-X.X (τ ω) ω
  let T' := fun ω => (T ω).toNNReal
  have hZ : Measurable Z :=
    measurable_pi_lambda _ fun t => (X.adapted t).mono (𝓕.le t) le_rfl
  have hX := rightContinuous_measurable_sections_joint_evaluation X.X
    (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hY (τ : Ω → ℝ≥0) (hm : Measurable τ) : Measurable (Y τ) :=
    measurable_pi_lambda _ fun t => (hX.comp ((hm.add_const t).prodMk measurable_id)).sub
      (hX.comp (hm.prodMk measurable_id))
  have hf := hY T' hTm.ennreal_toNNReal
  change Measure.map (fun ω => (B ω,Y T' ω)) (P.restrict A) =
    ((P.restrict A).map B).prod (P.map Z)
  apply Measure.ext_prod
  intro C D hC hD
  rw [Measure.map_apply (hBm.prodMk hf) (hC.prod hD),Measure.prod_prod,
    Measure.map_apply hBm hC]
  change (P.restrict A) (B ⁻¹' C ∩ (Y T') ⁻¹' D) = _
  rw [Measure.restrict_apply ((hBm hC).inter (hf hD)),Measure.restrict_apply (hBm hC)]
  let G := B ⁻¹' C ∩ A
  let H₀ := fun (n : ℕ) => {ω | T ω ≤ (n : ℝ≥0∞)}
  have hH₀ (n : ℕ) : MeasurableSet (H₀ n) :=
    measurableSet_le hTm measurable_const
  have mhH₀ : Monotone H₀ := fun n m h ω hw => by
    change T ω ≤ (m : ℝ≥0∞)
    exact (show T ω ≤ (n : ℝ≥0∞) from hw).trans (by exact_mod_cast h)
  have hGst : MeasurableSet[hT.measurableSpace] G := (hB hC).inter hA
  have hGm : MeasurableSet G := (hBm hC).inter hAm
  have hStep (n : ℕ) :
      P ((G ∩ H₀ n) ∩ (Y T') ⁻¹' D) = P (G ∩ H₀ n) * P.map Z D := by
    let S (ω : Ω) : ℝ≥0∞ := min (T ω) (n : ℝ≥0)
    let τ (ω : Ω) := (S ω).toNNReal
    have hS : IsStoppingTime 𝓕 S := hT.min_const (n : ℝ≥0)
    have hSfin (ω : Ω) : S ω ≠ ∞ :=
      ne_of_lt ((min_le_right _ _).trans_lt ENNReal.coe_lt_top)
    have hτm : Measurable τ :=
      (hS.measurable.mono hS.measurableSpace_le le_rfl).ennreal_toNNReal
    have hSC (s : ℝ≥0) : {ω : Ω | τ ω ≤ s} = {ω | S ω ≤ (s : ℝ≥0∞)} := by
      ext ω
      simp only [mem_setOf_eq]
      rw [← ENNReal.coe_toNNReal (hSfin ω),ENNReal.coe_le_coe]
    have hτ (s : ℝ≥0) : MeasurableSet[𝓕 s] {ω : Ω | τ ω ≤ s} := by
      rw [hSC s]
      exact hS.measurableSet_le s
    have hGcut : MeasurableSet[hT.measurableSpace] (G ∩ H₀ n) :=
      hGst.inter (hT.measurable measurableSet_Iic)
    have hGS : MeasurableSet[hS.measurableSpace] (G ∩ H₀ n) :=
      (hT.measurableSet_inter_le_const_iff G (n : ℝ≥0)).1 hGcut
    have hStopA (s : ℝ≥0) :
        MeasurableSet[𝓕 s] ((G ∩ H₀ n) ∩ {ω | τ ω ≤ s}) := by
      rw [hSC s]
      exact ((hS.measurableSet _).1 hGS).2 s
    let I := (G ∩ H₀ n).indicator (fun _ : Ω => (1 : ℝ))
    have hI : Measurable I := measurable_const.indicator (hGm.inter (hH₀ n))
    have hLaw := levy_strongMarkov_shiftedPath_indep_stoppedEvent X τ hτ (G ∩ H₀ n) hStopA
    change (P.map (fun ω => (I ω,Y τ ω))) = (P.map I).prod (P.map Z) at hLaw
    have hKey := congrArg (fun μ : Measure (ℝ × (ℝ≥0 → ℝ)) => μ ({(1 : ℝ)} ×ˢ D)) hLaw
    rw [Measure.map_apply (hI.prodMk (hY τ hτm)) ((measurableSet_singleton _).prod hD),
      Measure.prod_prod,Measure.map_apply hI (measurableSet_singleton _)] at hKey
    have hpre : I ⁻¹' {(1 : ℝ)} = G ∩ H₀ n := by
      ext ω
      by_cases hw : ω ∈ G ∩ H₀ n <;> simp [I,hw]
    rw [show (fun ω => (I ω,Y τ ω)) ⁻¹' ({(1 : ℝ)} ×ˢ D) =
      (I ⁻¹' {(1 : ℝ)}) ∩ (Y τ ⁻¹' D) from rfl,hpre] at hKey
    have hEQ : (G ∩ H₀ n) ∩ (Y τ) ⁻¹' D = (G ∩ H₀ n) ∩ (Y T') ⁻¹' D := by
      ext ω
      constructor <;> intro hw
      all_goals
        have he : τ ω = T' ω := by
          have hle : T ω ≤ ((n : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hw.1.2
          change (min (T ω) (n : ℝ≥0∞)).toNNReal = (T ω).toNNReal
          rw [min_eq_left (show T ω ≤ (n : ℝ≥0∞) from by exact_mod_cast hle)]
        exact ⟨hw.1,by simpa only [mem_preimage,Y,he] using hw.2⟩
    rwa [hEQ] at hKey
  have hU : (⋃ n : ℕ, G ∩ H₀ n) = G := by
    ext ω
    simp only [mem_iUnion,mem_inter_iff]
    constructor
    · rintro ⟨n, hn, _⟩
      exact hn
    · intro hw
      obtain ⟨n,hn⟩ := exists_nat_gt (T ω).toNNReal
      have hfin := (hAF ω hw.2).ne
      refine ⟨n,hw,?_⟩
      change T ω ≤ _
      rw [← ENNReal.coe_toNNReal hfin]
      exact_mod_cast hn.le
  have hU' : (⋃ n : ℕ, (G ∩ H₀ n) ∩ (Y T') ⁻¹' D) = G ∩ (Y T') ⁻¹' D := by
    rw [← iUnion_inter,hU]
  have hMon : Monotone (fun n : ℕ => G ∩ H₀ n) := fun _ _ h =>
    inter_subset_inter_right _ (mhH₀ h)
  have hMon' : Monotone (fun n : ℕ => (G ∩ H₀ n) ∩ (Y T') ⁻¹' D) := fun _ _ h =>
    inter_subset_inter_left _ (hMon h)
  have hM (n : ℕ) : MeasurableSet (G ∩ H₀ n) := hGm.inter (hH₀ n)
  have hM' (n : ℕ) : MeasurableSet ((G ∩ H₀ n) ∩ (Y T') ⁻¹' D) := (hM n).inter (hf hD)
  change P ((B ⁻¹' C ∩ (Y T') ⁻¹' D) ∩ A) = P G * P.map Z D
  rw [show (B ⁻¹' C ∩ (Y T') ⁻¹' D) ∩ A = G ∩ (Y T') ⁻¹' D by unfold G; ac_rfl,
    ← hU']
  rw [hMon'.measure_iUnion]
  have hUG : P G = ⨆ n, P (G ∩ H₀ n) := by
    calc
      P G = P (⋃ n : ℕ, G ∩ H₀ n) := congrArg P hU.symm
      _ = _ := hMon.measure_iUnion
  rw [hUG,ENNReal.iSup_mul]
  exact congrArg iSup (funext hStep)
