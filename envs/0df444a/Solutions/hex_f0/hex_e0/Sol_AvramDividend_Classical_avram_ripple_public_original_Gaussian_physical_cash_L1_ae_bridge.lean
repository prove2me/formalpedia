-- Prove2me | solution 1 for AvramDividend.Classical.avram_ripple_public_original_Gaussian_physical_cash_L1_ae_bridge
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:18.428543+00:00
-- url     : https://prove2.me/submissions/85b27843-6db3-4f1d-bedf-1e7ecd6a67e2

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped Topology

set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A : Set Ω) (hA : MeasurableSet A)
    (F N Occ : Ω → ℝ) (M E : ℕ → Ω → ℝ) (x Γ c : ℝ)
    (hFI : Integrable F P) (hMI : ∀ m, Integrable (M m) P)
    (hOI : Integrable Occ (P.restrict A)) (hNI : Integrable N P)
    (hEI : ∀ m, Integrable (E m) (P.restrict A))
    (hEpos : ∀ m, ∀ᵐ ω ∂(P.restrict A), 0 ≤ E m ω)
    (hEL1 : Tendsto (fun m => ∫ ω in A, E m ω ∂P) atTop (nhds (0 : ℝ)))
    (hML1 : Tendsto (fun m => ∫ ω, |N ω - M m ω| ∂P)
      atTop (nhds (0 : ℝ)))
    (hCash : ∀ m, ∀ᵐ ω ∂(P.restrict A),
      F ω - x - (Γ + c * Occ ω) ≤ M m ω + E m ω) :
    (∀ᵐ ω ∂(P.restrict A), F ω - x ≤ N ω + Γ + c * Occ ω) ∧
    Tendsto (fun m => ∫ ω in A, |N ω - M m ω| ∂P)
      atTop (nhds (0 : ℝ)) := by
  have hAbsI (m : ℕ) : Integrable (fun ω => |N ω - M m ω|) P :=
    (hNI.sub (hMI m)).abs
  have hRestrict : Tendsto (fun m => ∫ ω in A, |N ω - M m ω| ∂P)
      atTop (nhds (0 : ℝ)) := by
    apply squeeze_zero (fun m => integral_nonneg (fun ω => abs_nonneg _))
      (fun m => setIntegral_le_integral (hAbsI m)
        (Eventually.of_forall (fun ω => abs_nonneg _))) hML1
  refine ⟨?_, hRestrict⟩
  let G : Ω → ℝ := fun ω => max (F ω - x - (Γ + c * Occ ω) - N ω) 0
  have hGnonneg (ω : Ω) : 0 ≤ G ω := le_max_right _ _
  have hGmeas : AEStronglyMeasurable G (P.restrict A) := by
    exact (((hFI.aestronglyMeasurable.restrict.sub aestronglyMeasurable_const).sub
      (aestronglyMeasurable_const.add (hOI.aestronglyMeasurable.const_mul c))).sub
      hNI.aestronglyMeasurable.restrict).sup aestronglyMeasurable_const
  have hGbound (m : ℕ) : ∀ᵐ ω ∂(P.restrict A),
      G ω ≤ |N ω - M m ω| + E m ω := by
    filter_upwards [hCash m, hEpos m] with ω hcash he
    apply max_le
    · have hdiff := neg_abs_le (N ω - M m ω)
      linarith only [hcash, hdiff]
    · exact add_nonneg (abs_nonneg _) he
  have hGI : Integrable G (P.restrict A) :=
    ((hAbsI 0).restrict.add (hEI 0)).mono_nonneg hGmeas
      (Eventually.of_forall hGnonneg) (hGbound 0)
  have hGintle (m : ℕ) : (∫ ω in A, G ω ∂P) ≤
      (∫ ω in A, |N ω - M m ω| ∂P) + ∫ ω in A, E m ω ∂P := by
    rw [← integral_add (hAbsI m).restrict (hEI m)]
    exact integral_mono_ae hGI ((hAbsI m).restrict.add (hEI m)) (hGbound m)
  have hGint : (∫ ω in A, G ω ∂P) = 0 := by
    apply le_antisymm
    · have ht : Tendsto
          (fun m => (∫ ω in A, |N ω - M m ω| ∂P) + ∫ ω in A, E m ω ∂P)
          atTop (nhds (0 : ℝ)) := by simpa using hRestrict.add hEL1
      exact ge_of_tendsto' ht hGintle
    · exact integral_nonneg hGnonneg
  have hGzero : G =ᵐ[P.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hGnonneg) hGI).mp hGint
  filter_upwards [hGzero] with ω hzero
  have h := le_max_left (F ω - x - (Γ + c * Occ ω) - N ω) 0
  change max (F ω - x - (Γ + c * Occ ω) - N ω) 0 = 0 at hzero
  linarith only [h, hzero]
