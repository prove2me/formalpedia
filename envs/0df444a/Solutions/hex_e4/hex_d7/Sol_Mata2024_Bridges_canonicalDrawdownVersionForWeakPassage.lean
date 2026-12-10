-- Prove2me | solution 1 for Mata2024.Bridges.canonicalDrawdownVersionForWeakPassage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:08:26.016736+00:00
-- url     : https://prove2.me/submissions/ea2214fe-a2af-4bee-9df3-9102259ebe48

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_d3.hex_83.Thm_Noba2021_Bridges_adaptedDrawdownRegularVersion
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_51.hex_72.Thm_Noba2021_Bridges_strictPositivePassageMeasurable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ D : ℝ≥0 → Ω → ℝ,
      Adapted F D ∧ (∀ ω t, ContinuousWithinAt (fun s => D s ω) (Ici t) t) ∧
      Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) ∧
      (∀ a, Measurable (fun ω => (Noba2021.firstAbove D a ω : ℝ≥0∞))) ∧
      (∀ ω T, ∃ B, ∀ t ≤ T, D t ω ≤ B) ∧
      (∀ᵐ ω ∂P, ∀ t, D t ω = Kyprianou.Ch03.reflectedSup M.X 0 t ω) ∧
      (∀ᵐ ω ∂P, D 0 ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ a ≥ 0, (∀ t, upper M a a t ω = a-D t ω) ∧
        strictBelow (upper M a a) 0 ω = Noba2021.firstAbove D a ω) := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  obtain ⟨D,hM,hC,hB,hEq⟩ := Noba2021.Bridges.adaptedDrawdownRegularVersion N
  obtain ⟨Ev,hEm,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  have hmD (t : ℝ≥0) : Measurable (D t) := (hM t).mono (F.le t) le_rfl
  have hQ : Measurable (fun ω => fun t => D t ω) := measurable_pi_lambda _ hmD
  have hDJ : Measurable (fun p : Ω×ℝ => D p.2.toNNReal p.1) := by
    have H := hEm.comp ((hQ.comp measurable_fst).prodMk measurable_snd.real_toNNReal)
    convert H using 1
    funext p
    exact (hE (fun t => D t p.1) (hC p.1) p.2.toNNReal).symm
  refine ⟨D,hM,hC,hDJ,fun a => Noba2021.Bridges.strictPositivePassageMeasurable D a hmD hC,hB,hEq,?_,?_⟩
  · filter_upwards [hEq] with ω ho
    simp [ho 0,N,Kyprianou.Ch03.reflectedSup,LevyExtrema.SBA.runSup,congrFun M.levy.start_zero ω]
  filter_upwards [hEq] with ω ho
  intro a ha
  have hU (t : ℝ≥0) : upper M a a t ω = a-D t ω := by
    simp [upper,ho t,N]
  have hZ : upper M a a 0 ω = a := by
    simp [upper,Kyprianou.Ch03.reflectedSup,LevyExtrema.SBA.runSup,congrFun M.levy.start_zero ω]
  refine ⟨hU,?_⟩
  unfold strictBelow Noba2021.firstAbove
  congr 1
  ext s
  constructor
  · rintro ⟨t,ht,rfl⟩
    have ht0 : 0 < t := by
      by_contra hn
      have hh : t = 0 := le_antisymm (le_of_not_gt hn) bot_le
      rw [hh,hZ] at ht
      exact ht.not_ge ha
    rw [hU] at ht
    exact ⟨t,ht0,sub_neg.mp ht,rfl⟩
  · rintro ⟨t,ht0,ht,rfl⟩
    exact ⟨t,by rw [hU]; exact sub_neg.mpr ht,rfl⟩
