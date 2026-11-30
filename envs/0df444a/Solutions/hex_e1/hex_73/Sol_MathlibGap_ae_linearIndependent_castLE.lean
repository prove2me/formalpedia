-- Prove2me | solution 1 for MathlibGap.ae_linearIndependent_castLE
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-28T18:11:02.613444+00:00
-- url     : https://prove2.me/submissions/bd07dfaa-e418-4da3-8ca3-8972fc9b2255

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped Matrix

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : ∀ V : Submodule ℝ E, V ≠ ⊤ → μ V = 0) :
    ∀ (n k : ℕ) (hk : k ≤ n), k ≤ Module.finrank ℝ E →
      ∀ᵐ v ∂(Measure.pi fun _ : Fin n => μ),
        LinearIndependent ℝ (fun j : Fin k => v (Fin.castLE hk j)) := by
  intro n
  induction n with
  | zero =>
    intro k hk _
    obtain rfl : k = 0 := by omega
    exact Filter.Eventually.of_forall fun v => linearIndependent_empty_type
  | succ n ih =>
    intro k hk hkE
    cases k with
    | zero => exact Filter.Eventually.of_forall fun v => linearIndependent_empty_type
    | succ k =>
      have hk' : k ≤ n := by omega
      have h1 := ih k hk' (by omega)
      let P : E × (Fin n → E) → Prop := fun p =>
        LinearIndependent ℝ (Fin.cons p.1 (fun j : Fin k => p.2 (Fin.castLE hk' j)) : Fin (k + 1) → E)
      have hcont : Continuous fun p : E × (Fin n → E) =>
          (Fin.cons p.1 (fun j : Fin k => p.2 (Fin.castLE hk' j)) : Fin (k + 1) → E) := by
        refine continuous_pi fun j => ?_
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa using continuous_fst
        · simp only [Fin.cons_succ]; fun_prop
      have hmeas : MeasurableSet {p : E × (Fin n → E) | P p} :=
        (isOpen_setOfPred_linearIndependent.preimage hcont).measurableSet
      have hP : ∀ᵐ p ∂(μ.prod (Measure.pi fun _ : Fin n => μ)), P p := by
        rw [Measure.ae_prod_iff_ae_ae hmeas, Measure.ae_ae_comm hmeas]
        filter_upwards [h1] with y hy
        have hspan : Submodule.span ℝ (Set.range fun j : Fin k => y (Fin.castLE hk' j)) ≠ ⊤ := by
          intro htop
          have := finrank_range_le_card (R := ℝ) (fun j : Fin k => y (Fin.castLE hk' j))
          unfold Set.finrank at this
          rw [htop, finrank_top] at this
          simp at this
          omega
        filter_upwards [(measure_eq_zero_iff_ae_notMem).mp (hμ _ hspan)] with x hx
        exact linearIndependent_finCons.mpr ⟨hy, hx⟩
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
      filter_upwards [hmp.quasiMeasurePreserving.ae hP] with v hv
      convert hv using 1
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp; rfl
