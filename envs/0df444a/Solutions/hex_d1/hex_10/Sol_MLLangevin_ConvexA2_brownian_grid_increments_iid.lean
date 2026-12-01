-- Prove2me | solution 1 for MLLangevin.ConvexA2.brownian_grid_increments_iid
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:55:48.495178+00:00
-- url     : https://prove2.me/submissions/f4c63b57-b62a-4060-9eae-e8167a753982

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open EthierKurtz

namespace MLLangevin.ConvexA2


end MLLangevin.ConvexA2

open MLLangevin.ConvexA2

theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → SDEState d) (hW : IsStandardBrownian P W)
    (h : ℝ) (hh : 0 < h) :
    P.map (fun ω (k : ℕ) => W (((k + 1 : ℕ) : ℝ) * h).toNNReal ω - W (((k : ℕ) : ℝ) * h).toNNReal ω)
      = Measure.infinitePi (fun _ : ℕ =>
          (Measure.pi (fun _ : Fin d => gaussianReal 0 h.toNNReal)).map (WithLp.toLp 2)) := by
  set t : ℕ → ℝ≥0 := fun k => ((k : ℝ) * h).toNNReal with ht
  have tmono : Monotone t := by
    intro a b hab
    simp only [ht]
    exact Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hh.le)
  have hmeasW : ∀ s i, Measurable (fun ω => W s ω i) := by
    intro s i
    exact (measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 _).measurable.comp (hW.1 s))
  -- increments of coordinate i
  set Y : Fin d → ℕ → Ω → ℝ := fun i k ω => W (t (k + 1)) ω i - W (t k) ω i with hY
  have hYm : ∀ i k, Measurable (Y i k) := fun i k => (hmeasW _ i).sub (hmeasW _ i)
  have hYlaw : ∀ i k, P.map (Y i k) = gaussianReal 0 h.toNNReal := by
    intro i k
    have := (hW.2.2.1 i).toIsPreBrownianReal.hasLaw_sub (t (k + 1)) (t k)
    have hnd : nndist (t (k + 1) : ℝ) (t k : ℝ) = h.toNNReal := by
      apply NNReal.eq
      have e1 : ((t (k + 1) : ℝ≥0) : ℝ) = ((k + 1 : ℕ) : ℝ) * h :=
        Real.coe_toNNReal _ (by positivity)
      have e2 : ((t k : ℝ≥0) : ℝ) = (k : ℝ) * h := Real.coe_toNNReal _ (by positivity)
      rw [coe_nndist, Real.dist_eq, e1, e2, Real.coe_toNNReal _ hh.le]
      push_cast; rw [abs_of_nonneg (by nlinarith)]; ring
    rw [← hnd]
    exact this.map_eq
  have hind_i : ∀ i, iIndepFun (Y i) P := fun i =>
    (hW.2.2.1 i).toIsPreBrownianReal.hasIndepIncrements.nat tmono
  have hind : iIndepFun (fun i ω => (fun k => Y i k ω)) P := by
    have := hW.2.2.2.comp (fun _ (path : ℝ≥0 → ℝ) (k : ℕ) => path (t (k + 1)) - path (t k))
      (fun _ => measurable_pi_lambda _ fun k => (measurable_pi_apply _).sub (measurable_pi_apply _))
    exact this
  -- law of the doubly indexed family
  have hM1 : P.map (fun ω i k => Y i k ω)
      = Measure.infinitePi (fun _ : Fin d => Measure.infinitePi (fun _ : ℕ => gaussianReal 0 h.toNNReal)) := by
    rw [hind.map_fun_eq_infinitePi_map (fun i => measurable_pi_lambda _ (fun k => hYm i k))]
    congr 1; ext1 i
    rw [(hind_i i).map_fun_eq_infinitePi_map (hYm i)]
    congr 1; ext1 k; exact hYlaw i k
  have key : (fun ω (k : ℕ) => W (((k + 1 : ℕ) : ℝ) * h).toNNReal ω - W (((k : ℕ) : ℝ) * h).toNNReal ω)
      = (fun (g : ℕ → Fin d → ℝ) (k : ℕ) => WithLp.toLp 2 (g k)) ∘
        (MeasurableEquiv.curry ℕ (Fin d) ℝ) ∘
        (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.prodComm (Fin d) ℕ)) ∘
        (MeasurableEquiv.curry (Fin d) ℕ ℝ).symm ∘ (fun ω i k => Y i k ω) := by
    funext ω k
    ext i
    simp [hY, ht, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have m1 : Measurable (fun ω i k => Y i k ω) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k => hYm i k
  rw [key, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) m1, hM1,
    Measure.infinitePi_map_curry_symm (fun (_ : Fin d) (_ : ℕ) => gaussianReal 0 h.toNNReal),
    Measure.infinitePi_map_piCongrLeft (fun (_ : ℕ × Fin d) => gaussianReal 0 h.toNNReal) (Equiv.prodComm (Fin d) ℕ),
    Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin d) => gaussianReal 0 h.toNNReal),
    Measure.infinitePi_map_pi _ (fun _ => by fun_prop)]
  congr 1; ext1 k
  rw [Measure.infinitePi_eq_pi]


