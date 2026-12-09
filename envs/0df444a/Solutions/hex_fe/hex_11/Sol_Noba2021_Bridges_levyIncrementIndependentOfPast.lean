-- Prove2me | solution 1 for Noba2021.Bridges.levyIncrementIndependentOfPast
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:41.074741+00:00
-- url     : https://prove2.me/submissions/d809b733-aaf2-4614-91de-62acf1e0370b

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (s d : ℝ≥0) (g : Ω → ℝ) (hg : Measurable[F s] g) :
    IndepFun g (fun ω => M.X (s+d) ω-M.X s ω) P := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  let V := g ⁻¹' A
  have hV : MeasurableSet[F s] V := hg hA
  let I := V.indicator (fun _ : Ω => (1:ℝ))
  have hmI : Measurable I := measurable_const.indicator ((F.le s) V hV)
  let Y (ω : Ω) (t : ℝ≥0) := M.X (s+t) ω-M.X s ω
  let X (ω : Ω) : ℝ≥0 → ℝ := fun t => M.X t ω
  have hm (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  have hY : Measurable Y := measurable_pi_lambda _ (fun t => (hm (s+t)).sub (hm s))
  have hX : Measurable X := measurable_pi_lambda _ hm
  let τ : Ω → WithTop ℝ≥0 := fun _ => (s : WithTop ℝ≥0)
  have hτ : IsStoppingTime F τ := isStoppingTime_const F s
  have hVsp (t : ℝ≥0) : MeasurableSet[F t] (V ∩ {ω | τ ω ≤ (t:WithTop ℝ≥0)}) := by
    by_cases h : s ≤ t
    · have hset : {ω | τ ω ≤ (t:WithTop ℝ≥0)} = univ := by
        ext ω
        simp only [mem_setOf_eq,mem_univ,iff_true,τ]
        exact WithTop.coe_le_coe.mpr h
      rw [hset,inter_univ]
      exact F.mono h V hV
    · have hset : {ω | τ ω ≤ (t:WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [mem_setOf_eq,mem_empty_iff_false,iff_false,τ]
        exact fun hh => h (WithTop.coe_le_coe.mp hh)
      rw [hset,inter_empty]
      exact @MeasurableSet.empty Ω (F t)
  have H := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F M.X M.levy M.natural
    τ hτ (fun _ => s) (fun _ _ => rfl) V hVsp
  have hτall : {ω | (τ ω != ⊤) = true} = univ := by
    ext ω
    simp only [mem_setOf_eq,mem_univ,iff_true,τ]
    exact bne_iff_ne.mpr (WithTop.coe_ne_top : (s:WithTop ℝ≥0) ≠ ⊤)
  rw [hτall,Measure.restrict_univ] at H
  change Measure.map (fun ω => (I ω,Y ω)) P = (Measure.map I P).prod (Measure.map X P) at H
  let B' : Set (ℝ≥0 → ℝ) := {u | u d ∈ B}
  have hB' : MeasurableSet B' := measurable_pi_apply d hB
  let E := ({1} : Set ℝ) ×ˢ B'
  have hE : MeasurableSet E := (measurableSet_singleton _).prod hB'
  have hI : I ⁻¹' ({1} : Set ℝ) = V := by
    ext ω
    by_cases h : ω ∈ V <;> simp [I,h]
  have hZ := congrArg (fun μ : Measure (ℝ × (ℝ≥0 → ℝ)) => μ E) H
  rw [Measure.map_apply (hmI.prodMk hY) hE] at hZ
  change P ((fun ω => (I ω,Y ω)) ⁻¹' E) = ((P.map I).prod (P.map X)) E at hZ
  rw [show ((fun ω => (I ω,Y ω)) ⁻¹' E) = (I ⁻¹' ({1} : Set ℝ)) ∩
      ((fun ω => M.X (s+d) ω-M.X s ω) ⁻¹' B) from by rfl, hI] at hZ
  change _ = ((P.map I).prod (P.map X)) (({1} : Set ℝ) ×ˢ B') at hZ
  rw [Measure.prod_prod,Measure.map_apply hmI (measurableSet_singleton _),hI,
    Measure.map_apply hX hB'] at hZ
  have hstation := (M.levy.stationary_increments s d).map_eq
  change P.map (fun ω => M.X (s+d) ω-M.X s ω) =
    P.map (fun ω => M.X d ω-M.X 0 ω) at hstation
  rw [M.levy.start_zero] at hstation
  simp only [sub_zero] at hstation
  have he := congrArg (fun μ : Measure ℝ => μ B) hstation
  have hi : Measurable (fun ω => M.X (s+d) ω-M.X s ω) := (hm (s+d)).sub (hm s)
  rw [Measure.map_apply hi hB,Measure.map_apply (hm d) hB] at he
  rw [he]
  exact hZ
