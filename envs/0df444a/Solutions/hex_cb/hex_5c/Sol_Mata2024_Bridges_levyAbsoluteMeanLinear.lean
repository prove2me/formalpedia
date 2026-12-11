-- Prove2me | solution 1 for Mata2024.Bridges.levyAbsoluteMeanLinear
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:58:21.98001+00:00
-- url     : https://prove2.me/submissions/69d0edbf-bbc0-4b1f-81af-32b0e4b533e4

import Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
import Theorems.hex_23.hex_df.Thm_Mata2024_Bridges_finiteExtremaFromUnitMoment
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Theorems.hex_84.hex_00.Thm_Noba2021_Bridges_compactPathSupUnitBound
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0,
      (∫ ω,|M.X t ω| ∂P) ≤ C*(1+(t:ℝ)) := by
  let V (t : ℝ≥0) := ∫ ω,|M.X t ω| ∂P
  let Q (ω : Ω) := LevyExtrema.SBA.runSup (fun t => |M.X t ω|) 1
  let v := ∫ ω,Q ω ∂P
  have hi (t : ℝ≥0) := Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM t
  have hm (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  have hQ := Mata2024.Bridges.finiteExtremaFromUnitMoment P F M hM 1
  have hs (s t : ℝ≥0) : V (s+t) ≤ V s+V t := by
    have H := (M.levy.stationary_increments s t).map_eq
    change P.map (fun ω => M.X (s+t) ω-M.X s ω) = P.map (fun ω => M.X t ω-M.X 0 ω) at H
    rw [M.levy.start_zero] at H
    simp only [sub_zero] at H
    have h := congrArg (fun μ : Measure ℝ => ∫ z,|z| ∂μ) H
    rw [integral_map (show AEMeasurable (fun ω => M.X (s+t) ω-M.X s ω) P from ((hm (s+t)).sub (hm s)).aemeasurable) continuous_abs.aestronglyMeasurable,
      integral_map (hm t).aemeasurable continuous_abs.aestronglyMeasurable] at h
    change (∫ ω,|M.X (s+t) ω-M.X s ω| ∂P) = V t at h
    have hE := integral_mono (hi (s+t)).abs ((hi s).abs.add (((hi (s+t)).sub (hi s)).abs))
      (fun ω => by
        change |M.X (s+t) ω| ≤ |M.X s ω|+|M.X (s+t) ω-M.X s ω|
        have H := abs_add_le (M.X s ω) (M.X (s+t) ω-M.X s ω)
        simpa only [add_comm (M.X s ω),sub_add_cancel] using H)
    change V (s+t) ≤ ∫ ω,|M.X s ω|+|M.X (s+t) ω-M.X s ω| ∂P at hE
    rw [integral_add (hi s).abs
      (show Integrable (fun ω => |M.X (s+t) ω-M.X s ω|) P from (((hi (s+t)).sub (hi s)).abs)),h] at hE
    exact hE
  have hn (n : ℕ) : V (n:ℝ≥0) ≤ (n:ℝ)*V 1 := by
    induction n with
    | zero => simp [V,M.levy.start_zero]
    | succ n ih =>
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,one_mul]
      exact (hs _ _).trans (add_le_add ih le_rfl)
  have he := Kyprianou.Ch07.Bridges.unitOscillationBoundsCadlag P M.X (Noba2021.Bridges.realLevyLawAdapter M)
  have hQ₀ (s : ℝ≥0) (hs : s ≤ 1) : ∀ᵐ ω ∂P, |M.X s ω| ≤ Q ω := by
    filter_upwards [he] with ω ho
    have H := Noba2021.Bridges.compactPathSupUnitBound (fun t => M.X t ω)
      (fun j => Kyprianou.Ch07.maximalUnitIncrement M.X j ω) (congrFun M.levy.start_zero ω)
      ho 0 1 (by norm_num)
    exact le_csSup H.1 ⟨s,⟨bot_le,hs⟩,rfl⟩
  have hv (s : ℝ≥0) (hs : s ≤ 1) : V s ≤ v := integral_mono_ae (hi s).abs hQ (hQ₀ s hs)
  have hv₀ : 0 ≤ v := by
    have H := hv 0 bot_le
    simpa [V,M.levy.start_zero] using H
  have hv1 : 0 ≤ V 1 := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨V 1+v,add_nonneg hv1 hv₀,?_⟩
  intro t
  let n := ⌊t⌋₊
  let δ := t-(n:ℝ≥0)
  have hnT : (n:ℝ≥0) ≤ t := Nat.floor_le bot_le
  have hδ : δ ≤ 1 := by
    have HH : t < (n:ℝ≥0)+1 := Nat.lt_floor_add_one _
    exact (tsub_le_iff_right.mpr (by simpa only [add_comm] using HH.le))
  have hAdd : (n:ℝ≥0)+δ = t := add_tsub_cancel_of_le hnT
  have H := (hs (n:ℝ≥0) δ).trans (add_le_add (hn n) (hv δ hδ))
  rw [hAdd] at H
  have hN : (n:ℝ) ≤ t := by exact_mod_cast hnT
  have H₀ := mul_nonneg hv₀ (show 0 ≤ (t:ℝ) from t.coe_nonneg)
  have H₁ := mul_le_mul_of_nonneg_right hN hv1
  linarith
