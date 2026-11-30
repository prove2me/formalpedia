-- Prove2me | solution 1 for Kyprianou.Ch05.levyIrregularTailDiscountBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:42:56.618171+00:00
-- url     : https://prove2.me/submissions/8a746d0c-2a45-4594-b2c2-f76319297568

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_7c.hex_5a.Thm_Kyprianou_Ch05_levyIrregularTailClocksV1
import Theorems.hex_e8.hex_23.Thm_Kyprianou_Ch05_discountedHitPayoffInfV1
import Theorems.hex_c4.hex_f6.Thm_Kyprianou_Ch05_levyDiscountedHitAfterStopIntegralV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The strong Markov property bounds the discount of the finite limiting return. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    (y : ℕ → ℝ) (hy : ∀ n, y n ≠ 0) (hy0 : Tendsto y atTop (nhds 0))
    (hirreg : P {w | (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0} = 0) :
    let Tn := fun n w => ⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y (n+j)} w
    let T := fun w => ⨆ n : ℕ, Tn n w
    let D := fun t : WithTop ℝ≥0 => if t = ⊤ then 0 else
      ENNReal.ofReal (Real.exp (-((t.untopD 0 : ℝ≥0) : ℝ)))
    let L := ∫⁻ w, D (T w) ∂P
    (∀ n, H (y n) ≤ ∫⁻ w, D (Tn n w) ∂P) ∧
    (∀ n, L ≤ (∫⁻ w, D (Tn n w) ∂P) * (⨆ j : ℕ, H (-y (n+j)))) := by
  classical
  let Tn (n : ℕ) (w : Ω) := ⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y (n+j)} w
  let T (w : Ω) := ⨆ n : ℕ, Tn n w
  let D (t : WithTop ℝ≥0) := if t = ⊤ then 0 else
    ENNReal.ofReal (Real.exp (-((t.untopD 0 : ℝ≥0) : ℝ)))
  obtain ⟨ht,hT,hm,ha⟩ := Kyprianou.Ch05.levyIrregularTailClocksV1 P F X hX hF y hy hy0 hirreg
  have hcoe (t : WithTop ℝ≥0) (h : t ≠ ⊤) :
      t = ((t.untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
    induction t using WithTop.recTopCoe with
    | top => exact (h rfl).elim
    | coe r => rfl
  have hDa : Antitone D := by
    intro a b hab
    by_cases hb : b = ⊤
    · simp [D,hb]
    have ha' := ne_top_of_le_ne_top hb hab
    have hle : a.untopD 0 ≤ b.untopD 0 := by
      rw [hcoe a ha',hcoe b hb] at hab
      exact WithTop.coe_le_coe.mp hab
    simp only [D,ha',hb,if_false]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hle)))
  have hDm : Measurable D := by
    apply Measurable.ite (measurableSet_singleton ⊤) measurable_const
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_neg.comp (measurable_coe_nnreal_real.comp (WithTop.measurable_untopD 0))))
  change (∀ n, H (y n) ≤ ∫⁻ w, D (Tn n w) ∂P) ∧
    (∀ n, (∫⁻ w, D (T w) ∂P) ≤ (∫⁻ w, D (Tn n w) ∂P) *
      (⨆ j : ℕ, H (-y (n+j))))
  constructor
  · intro n
    rw [hH]
    apply lintegral_mono
    intro w
    dsimp only
    rw [Kyprianou.Ch05.discountedHitPayoffInfV1 (fun t => X t w) (y n)]
    change D (Kyprianou.Ch03.firstHittingTime X {y n} w) ≤ D (Tn n w)
    apply hDa
    simpa only [Nat.add_zero] using (iInf_le
      (fun j : ℕ => Kyprianou.Ch03.firstHittingTime X {y (n+j)} w) 0)
  · intro n
    let B : Set Ω := {w | Tn n w ≠ ⊤}
    let s (w : Ω) := (Tn n w).untopD 0
    let E (w : Ω) : ℝ≥0∞ := ⨆ t : Ioi (s w),
      if X t w = 0 then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0
    let C : ℝ≥0∞ := ⨆ j : ℕ, H (-y (n+j))
    have hB : MeasurableSet B :=
      ((ht n).measurable.mono (ht n).measurableSpace_le le_rfl)
        (measurableSet_singleton ⊤).compl
    have hbound : (∫⁻ w, D (T w) ∂P) ≤ ∫⁻ w in B, E w ∂P := by
      rw [← lintegral_indicator hB]
      apply lintegral_mono_ae
      filter_upwards [ha] with w hw
      by_cases hf : T w = ⊤
      · simp [D,hf]
      have hnf : Tn n w ≠ ⊤ := ne_top_of_le_ne_top hf (le_iSup (fun k => Tn k w) n)
      have hlt := (hw.2 hf).2.2 n
      change Tn n w < T w at hlt
      rw [hcoe _ hnf,hcoe _ hf] at hlt
      have hlt' : s w < (T w).untopD 0 := WithTop.coe_lt_coe.mp hlt
      rw [Set.indicator_of_mem (show w ∈ B from hnf)]
      simp only [D,hf,if_false,E]
      have hz : X ((T w).untopD 0) w = 0 := (hw.2 hf).2.1
      exact le_iSup_of_le ⟨(T w).untopD 0,hlt'⟩ (by simp [hz])
    have hmark : (∫⁻ w in B, E w ∂P) =
        ∫⁻ w in B, ENNReal.ofReal (Real.exp (-(s w : ℝ))) * H (-X (s w) w) ∂P := by
      simpa only [B,s,E,zero_sub,← hH] using
        Kyprianou.Ch05.levyDiscountedHitAfterStopIntegralV1 P F X hX hF (Tn n) (ht n) 0
    calc
      _ ≤ ∫⁻ w in B, E w ∂P := hbound
      _ = _ := hmark
      _ ≤ ∫⁻ w in B, D (Tn n w) * C ∂P := by
        apply lintegral_mono_ae
        rw [ae_restrict_iff' hB]
        filter_upwards [ha] with w hw hwB
        have hf : Tn n w ≠ ⊤ := hwB
        obtain ⟨j,hj,hx⟩ := hw.1 n hf
        simp only [D,hf,if_false]
        apply mul_le_mul_right
        change H (-X ((Tn n w).untopD 0) w) ≤ C
        change X ((Tn n w).untopD 0) w = y j at hx
        rw [hx]
        have he : n + (j-n) = j := by omega
        simpa only [he] using (le_iSup (fun k : ℕ => H (-y (n+k))) (j-n))
      _ = (∫⁻ w in B, D (Tn n w) ∂P) * C := by
        exact lintegral_mul_const C (hDm.comp ((ht n).measurable.mono
          (ht n).measurableSpace_le le_rfl))
      _ = _ := by
        congr 1
        rw [← lintegral_indicator hB]
        apply lintegral_congr
        intro w
        by_cases hf : Tn n w = ⊤
        · simp [B,D,hf]
        · exact Set.indicator_of_mem (show w ∈ B from hf) _
