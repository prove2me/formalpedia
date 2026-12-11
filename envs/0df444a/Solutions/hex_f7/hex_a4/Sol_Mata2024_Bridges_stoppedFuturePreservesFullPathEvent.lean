-- Prove2me | solution 1 for Mata2024.Bridges.stoppedFuturePreservesFullPathEvent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:14.869766+00:00
-- url     : https://prove2.me/submissions/5ec703fb-30cb-426b-90aa-e748f34a5e0e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
import Theorems.hex_26.hex_23.Thm_Kyprianou_Ch03_strongMarkovAtExtendedStoppingTime
import Theorems.hex_1e.hex_17.Thm_Noba2021_Bridges_finiteStoppingEventMeasurable
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false


-- PROVE2ME TARGET PREAMBLE END

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (s : Ω → ℝ≥0) (hs : ∀ ω, τ ω ≠ ⊤ → τ ω = (s ω:WithTop ℝ≥0))
    (E : Set (ℝ≥0→ℝ)) (hEm : MeasurableSet E)
    (hX : ∀ᵐ ω ∂P, (fun t => M.X t ω) ∈ E) :
    ∀ᵐ ω ∂P, τ ω ≠ ⊤ → (fun u => M.X (s ω+u) ω-M.X (s ω) ω) ∈ E := by
  let G (ω : Ω) (u : ℝ≥0) := M.X (s ω+u) ω-M.X (s ω) ω
  let X (ω : Ω) (u : ℝ≥0) := M.X u ω
  let S := {ω | τ ω ≠ ⊤}
  let μ := P.restrict S
  let I (_ : Ω) : ℝ := 0
  let J (ω : Ω) := (I ω,G ω)
  have hSm := Noba2021.Bridges.finiteStoppingEventMeasurable F τ hτ
  have hmX : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hEzero : (P.map X) Eᶜ = 0 := by
    rw [Measure.map_apply hmX hEm.compl]
    apply measure_eq_zero_iff_ae_notMem.mpr
    exact hX.mono (fun _ hw hw' => hw' hw)
  have hLaw := Kyprianou.Ch03.strongMarkovAtExtendedStoppingTime P F M.X M.levy M.natural
    τ hτ s (fun ω hw => hs ω (bne_iff_ne.mp hw)) ∅ (fun t =>
      (@MeasurableSet.empty Ω (F t)).inter (hτ t))
  have hS : {ω | (τ ω != ⊤) = true} = S := by
    ext ω
    exact bne_iff_ne
  rw [hS] at hLaw
  simp only [Set.indicator_empty] at hLaw
  change μ.map J = (μ.map I).prod (P.map X) at hLaw
  have hG : ∀ᵐ ω ∂μ, G ω ∈ E := by
    by_cases hJ : AEMeasurable J μ
    · have hmeasure := congrArg (fun m : Measure (ℝ × (ℝ≥0 → ℝ)) => m (univ ×ˢ Eᶜ)) hLaw
      rw [Measure.map_apply_of_aemeasurable hJ (MeasurableSet.univ.prod hEm.compl),
        Measure.prod_prod,hEzero,mul_zero] at hmeasure
      exact (measure_eq_zero_iff_ae_notMem.mp hmeasure).mono (fun ω hw => by
        by_contra hn
        exact hw ⟨mem_univ _,hn⟩)
    · rw [Measure.map_of_not_aemeasurable hJ] at hLaw
      have hh := congrArg (fun m : Measure (ℝ × (ℝ≥0 → ℝ)) => m (univ ×ˢ univ)) hLaw
      have hI : μ.map I univ = μ univ := Measure.map_apply measurable_const MeasurableSet.univ
      have hXall : P.map X univ = 1 := by rw [Measure.map_apply hmX MeasurableSet.univ,preimage_univ,measure_univ]
      rw [Measure.coe_zero,Pi.zero_apply,Measure.prod_prod,hI,hXall,mul_one] at hh
      have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp hh.symm
      simp [hμ]
  exact (ae_restrict_iff' hSm).mp hG
