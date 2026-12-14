-- Prove2me | solution 1 for PGLandscape.FiniteHorizon.occupancy_balance
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-14T16:42:45.905181+00:00
-- url     : https://prove2.me/submissions/38dbf73f-f77e-45b4-bafd-f6d939276ae6

import Mathlib
import Definitions.hex_91.hex_9b.Def_PGLandscape_Closure_MDP

set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

open MeasureTheory ProbabilityTheory
namespace PGLandscape.FiniteHorizon

open PGLandscape.Closure

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- `iterKernel` is a Markov kernel. -/
lemma iterKernel_isMarkov (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    IsMarkovKernel (iterKernel M π t) := by
  induction t with
  | zero => rw [iterKernel]; infer_instance
  | succ n ih =>
    rw [iterKernel]
    haveI hstep : IsMarkovKernel (stepKernel M π) := by rw [stepKernel]; infer_instance
    haveI := ih
    infer_instance

/-- `ρ` pushed through `t` steps of the chain is a probability measure. -/
lemma bind_iterKernel_isProbability (M : MDP S A) (π : MPolicy S A) (t : ℕ) :
    IsProbabilityMeasure (M.ρ.bind (iterKernel M π t)) := by
  haveI h : IsMarkovKernel (iterKernel M π t) := iterKernel_isMarkov M π t
  exact isProbabilityMeasure_bind (Kernel.aemeasurable _)
    (Filter.Eventually.of_forall fun x => by infer_instance)

/-- The discount weights sum to one. -/
lemma tsum_discount_weights (M : MDP S A) :
    (∑' t : ℕ, ENNReal.ofReal ((1 - M.γ) * M.γ ^ t)) = 1 := by
  have hγ0 : 0 ≤ M.γ := M.γ_pos.le
  have h1γ : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
  have hfac : ∀ t : ℕ, ENNReal.ofReal ((1 - M.γ) * M.γ ^ t)
      = ENNReal.ofReal (1 - M.γ) * ENNReal.ofReal (M.γ ^ t) := by
    intro t
    rw [ENNReal.ofReal_mul (le_of_lt h1γ)]
  calc (∑' t : ℕ, ENNReal.ofReal ((1 - M.γ) * M.γ ^ t))
      = ∑' t : ℕ, ENNReal.ofReal (1 - M.γ) * ENNReal.ofReal (M.γ ^ t) :=
        tsum_congr hfac
    _ = ENNReal.ofReal (1 - M.γ) * ∑' t : ℕ, ENNReal.ofReal (M.γ ^ t) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (1 - M.γ) * ENNReal.ofReal (1 - M.γ)⁻¹ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => pow_nonneg hγ0 t)
          (summable_geometric_of_lt_one hγ0 M.γ_lt_one),
          tsum_geometric_of_lt_one hγ0 M.γ_lt_one]
    _ = 1 := by
        rw [← ENNReal.ofReal_mul (le_of_lt h1γ), mul_inv_cancel₀ (ne_of_gt h1γ),
          ENNReal.ofReal_one]

/-- The occupancy measure is a probability measure. -/
lemma occupancy_univ (M : MDP S A) (π : MPolicy S A) : occupancy M π Set.univ = 1 := by
  calc occupancy M π Set.univ
      = ∑' t : ℕ, ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) *
          (M.ρ.bind (iterKernel M π t)) Set.univ := by
        rw [occupancy, Measure.sum_apply
          (fun t => ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) • (M.ρ.bind (iterKernel M π t)))
          MeasurableSet.univ]
        exact tsum_congr fun t => by rw [Measure.smul_apply, smul_eq_mul]
    _ = ∑' t : ℕ, ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) := by
        refine tsum_congr fun t => ?_
        haveI : IsProbabilityMeasure (M.ρ.bind (iterKernel M π t)) :=
          bind_iterKernel_isProbability M π t
        simp only [measure_univ, mul_one]
    _ = 1 := tsum_discount_weights M

/-- Lemma 17 (balance equation), p. 38: `η_π(M) = ∫_S [(1 − γ) ρ(M) + γ P(M | s, π(s))] η_π(ds)`. -/
theorem occupancy_balance (M : MDP S A) (π : MPolicy S A) (B : Set S)
    (hB : MeasurableSet B) :
    occupancy M π B =
      ∫⁻ s, (ENNReal.ofReal (1 - M.γ) * M.ρ B + ENNReal.ofReal M.γ * stepKernel M π s B)
        ∂(occupancy M π) := by
  have hγ0 : 0 ≤ M.γ := M.γ_pos.le
  have h1γ : 0 < 1 - M.γ := by linarith [M.γ_lt_one]
  set c : ℕ → ENNReal := fun t => ENNReal.ofReal ((1 - M.γ) * M.γ ^ t) with hc
  set a : ℕ → ENNReal := fun t => (M.ρ.bind (iterKernel M π t)) B with ha
  -- the left-hand side
  have hLHS : occupancy M π B = ∑' t : ℕ, c t * a t := by
    rw [occupancy, Measure.sum_apply (fun t => c t • (M.ρ.bind (iterKernel M π t))) hB]
    exact tsum_congr fun t => by rw [Measure.smul_apply, smul_eq_mul]
  -- the lintegral of the one-step kernel against the occupancy
  have hPm : Measurable fun s => stepKernel M π s B := Kernel.measurable_coe (stepKernel M π) hB
  have hInt : ∫⁻ s, stepKernel M π s B ∂(occupancy M π) = ∑' t : ℕ, c t * a (t+1) := by
    rw [occupancy,
      lintegral_sum_measure (fun s => stepKernel M π s B)
        (fun t => c t • (M.ρ.bind (iterKernel M π t)))]
    refine tsum_congr fun t => ?_
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    rw [ha]
    dsimp only
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) hPm.aemeasurable,
      Measure.bind_apply hB (Kernel.aemeasurable _)]
    exact lintegral_congr fun x => by
      rw [show iterKernel M π (t+1) = stepKernel M π ∘ₖ iterKernel M π t from rfl]
      exact (Kernel.comp_apply' (stepKernel M π) (iterKernel M π t) x hB).symm
  -- the geometric shift
  have hγc : ∀ t : ℕ, c (t+1) = ENNReal.ofReal M.γ * c t := by
    intro t
    simp only [hc]
    rw [← ENNReal.ofReal_mul M.γ_pos.le]
    congr 1
    rw [pow_succ]
    ring
  have hshift : ∑' t : ℕ, c (t+1) * a (t+1) = ENNReal.ofReal M.γ * ∑' t : ℕ, c t * a (t+1) := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun t => by rw [hγc t, mul_assoc]
  have hsplit : ∑' t : ℕ, c t * a t = c 0 * a 0 + ∑' t : ℕ, c (t+1) * a (t+1) :=
    tsum_eq_zero_add' (f := fun t => c t * a t) ENNReal.summable
  have hc0 : c 0 = ENNReal.ofReal (1 - M.γ) := by simp [hc]
  have ha0 : a 0 = M.ρ B := by
    have hρ : M.ρ.bind (iterKernel M π 0) = M.ρ := by
      rw [show iterKernel M π 0 = Kernel.id from rfl,
        show (⇑Kernel.id : S → Measure S) = (fun x => Measure.dirac x) from
          funext fun x => Kernel.id_apply x,
        Measure.bind_dirac]
    simp only [ha]
    rw [hρ]
  -- the right-hand side
  have hRHS : ∫⁻ s, (ENNReal.ofReal (1 - M.γ) * M.ρ B + ENNReal.ofReal M.γ * stepKernel M π s B)
        ∂(occupancy M π)
      = ENNReal.ofReal (1 - M.γ) * M.ρ B + ENNReal.ofReal M.γ * ∑' t : ℕ, c t * a (t+1) := by
    rw [lintegral_add_left measurable_const, lintegral_const, occupancy_univ, mul_one]
    congr 1
    rw [lintegral_const_mul (ENNReal.ofReal M.γ) hPm, hInt]
  calc occupancy M π B
      = ∑' t : ℕ, c t * a t := hLHS
    _ = c 0 * a 0 + ∑' t : ℕ, c (t+1) * a (t+1) := hsplit
    _ = ENNReal.ofReal (1 - M.γ) * M.ρ B
          + ENNReal.ofReal M.γ * ∑' t : ℕ, c t * a (t+1) := by
        rw [hc0, ha0, hshift]
    _ = ∫⁻ s, (ENNReal.ofReal (1 - M.γ) * M.ρ B + ENNReal.ofReal M.γ * stepKernel M π s B)
          ∂(occupancy M π) := hRHS.symm

end PGLandscape.FiniteHorizon

open MeasureTheory ProbabilityTheory

/-- Lemma 17 (balance equation), arXiv:1906.01786v3, p. 38: for every measurable stationary policy
`π` and every measurable `M ⊆ S`, `η_π(M) = ∫_S [(1 − γ) ρ(M) + γ P(M | s, π(s))] η_π(ds)`. -/
theorem solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : PGLandscape.Closure.MDP S A) (π : PGLandscape.Closure.MPolicy S A) (B : Set S)
    (hB : MeasurableSet B) :
    PGLandscape.Closure.occupancy M π B =
      ∫⁻ s, (ENNReal.ofReal (1 - M.γ) * M.ρ B + ENNReal.ofReal M.γ * PGLandscape.Closure.stepKernel M π s B)
        ∂(PGLandscape.Closure.occupancy M π) :=
  PGLandscape.FiniteHorizon.occupancy_balance M π B hB
