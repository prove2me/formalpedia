-- Prove2me | solution 1 for Kyprianou.Ch05.levyIrregularCountableHitLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:45:12.524623+00:00
-- url     : https://prove2.me/submissions/0d7f86df-aa63-4ddb-b4b3-46bef67c95ce

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_17.hex_9e.Thm_Kyprianou_Ch05_levyCountableHitRegularZeroOneV1
import Theorems.hex_7c.hex_5a.Thm_Kyprianou_Ch05_levyIrregularTailClocksV1
import Theorems.hex_3a.hex_af.Thm_Kyprianou_Ch05_extendedClockDiscountMeanTendstoV1
import Theorems.hex_fc.hex_12.Thm_Kyprianou_Ch05_levyIrregularTailDiscountBoundsV1
import Theorems.hex_9a.hex_b3.Thm_Kyprianou_Ch05_levyCountableHitRegularOfMeanTendstoOneV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Positive limiting hitting means for an irregular level sequence force
the opposite-level means to converge to one, and reflection is regular. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (H : ℝ → ℝ≥0∞)
    (hH : ∀ z, H z = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = z then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    (y : ℕ → ℝ) (hy : ∀ n, y n ≠ 0)
    (hy0 : Tendsto y atTop (nhds 0))
    (hirreg : P {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {y n} w) = 0} ≠ 1)
    (b c : ℝ) (hc : 0 < c)
    (hlim : Tendsto (fun n => (H (y n)).toReal) atTop (nhds c))
    (hb : Tendsto (fun n => (H (-y n)).toReal) atTop (nhds b)) :
    b = 1 ∧
      P {w | (⨅ n : ℕ, Kyprianou.Ch03.firstHittingTime X {-y n} w) = 0} = 1 := by
  have hir := (Kyprianou.Ch05.levyCountableHitRegularZeroOneV1 P F X hX hF y).resolve_right hirreg
  let Tn (n : ℕ) (w : Ω) := ⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y (n+j)} w
  let T (w : Ω) := ⨆ n : ℕ, Tn n w
  let D (t : WithTop ℝ≥0) := if t = ⊤ then 0 else
    ENNReal.ofReal (Real.exp (-((t.untopD 0 : ℝ≥0) : ℝ)))
  let M (n : ℕ) := ∫⁻ w, D (Tn n w) ∂P
  let L := ∫⁻ w, D (T w) ∂P
  obtain ⟨ht,hT,hm,_⟩ := Kyprianou.Ch05.levyIrregularTailClocksV1 P F X hX hF y hy hy0 hir
  have hM : Tendsto M atTop (nhds L) :=
    Kyprianou.Ch05.extendedClockDiscountMeanTendstoV1 P F Tn T ht hT hm (fun _ => rfl)
  obtain ⟨hlow,hupp⟩ := Kyprianou.Ch05.levyIrregularTailDiscountBoundsV1 P F X hX hF H hH y hy hy0 hir
  have hHb (x : ℝ) : H x ≤ 1 := by
    rw [hH]
    calc
      _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
        apply lintegral_mono
        intro w
        apply iSup_le
        intro t
        split_ifs
        · rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.1.2))
        · exact zero_le
      _ = 1 := by simp
  have hco (x : ℝ) : ENNReal.ofReal (H x).toReal = H x :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hHb x))
  have hcl : Tendsto (fun n => H (y n)) atTop (nhds (ENNReal.ofReal c)) := by
    simpa only [Function.comp_def,hco] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim)
  have hLc : ENNReal.ofReal c ≤ L := le_of_tendsto_of_tendsto hcl hM
    (Eventually.of_forall hlow)
  have hLp : 0 < L := (ENNReal.ofReal_pos.mpr hc).trans_le hLc
  have hL1 : L ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
        apply lintegral_mono
        intro w
        by_cases h : T w = ⊤
        · simp [D,h]
        · simp only [D,h,if_false]
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ((T w).untopD 0).2))
      _ = 1 := by simp
  have hLfin := ne_top_of_le_ne_top ENNReal.one_ne_top hL1
  have hb0 : 0 ≤ b := ge_of_tendsto' hb (fun _ => ENNReal.toReal_nonneg)
  have hb1 : b ≤ 1 := le_of_tendsto' hb (fun n => by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hHb (-y n)))
  have hbe : b = 1 := by
    by_contra hne
    have hlt : b < 1 := lt_of_le_of_ne hb1 hne
    let q := (b+1)/2
    have hq0 : 0 ≤ q := by dsimp [q]; linarith
    have hq1 : q < 1 := by dsimp [q]; linarith
    have hbq : b < q := by dsimp [q]; linarith
    have he : ∀ᶠ n : ℕ in atTop, (H (-y n)).toReal < q := hb.eventually (gt_mem_nhds hbq)
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    have hup : ∀ᶠ n : ℕ in atTop, L ≤ M n * ENNReal.ofReal q := by
      filter_upwards [eventually_ge_atTop N] with n hn
      refine (hupp n).trans ?_
      change M n * (⨆ j : ℕ, H (-y (n+j))) ≤ M n * ENNReal.ofReal q
      apply mul_le_mul_right
      apply iSup_le
      intro j
      rw [← hco (-y (n+j))]
      exact ENNReal.ofReal_le_ofReal (hN _ (by omega)).le
    have ht := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal q) hM (Or.inr ENNReal.ofReal_ne_top)
    have hineq : L ≤ L * ENNReal.ofReal q := ge_of_tendsto ht hup
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hLfin ENNReal.ofReal_ne_top) hineq
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hq0] at hreal
    have hp := ENNReal.toReal_pos hLp.ne' hLfin
    nlinarith
  refine ⟨hbe, ?_⟩
  rw [hbe] at hb
  exact Kyprianou.Ch05.levyCountableHitRegularOfMeanTendstoOneV1 P F X hX hF H hH (fun n => -y n) hb
