-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.monotoneDiscountLimitSqueezesClockPayoffV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:24:02.894691+00:00
-- url     : https://prove2.me/submissions/96cab262-e3d0-4de0-b32e-35220d57c89b

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (f : ℕ → Ω → ℝ) (g b : Ω → ℝ)
    (hm : ∀ n, AEMeasurable (f n) P) (hgm : AEMeasurable g P)
    (hanti : ∀ w, Antitone (fun n => f n w))
    (hbd : ∀ n w, 0 ≤ f n w ∧ f n w ≤ 1)
    (hg0 : ∀ w, 0 ≤ g w)
    (hgl : ∀ w, g w ≤ b w) (hbl : ∀ n w, b w ≤ f n w)
    (hLim : Tendsto (fun n => ∫ w, f n w ∂P) atTop (𝓝 (∫ w, g w ∂P))) :
    b =ᵐ[P] g := by
  let F := fun w => ⨅ n, f n w
  have hLower (w : Ω) : BddBelow (Set.range (fun n => f n w)) :=
    ⟨0, fun _ hx => by obtain ⟨n, rfl⟩ := hx; exact (hbd n w).1⟩
  have hbf (w : Ω) : b w ≤ F w := le_ciInf (fun n => hbl n w)
  have hgf (w : Ω) : g w ≤ F w := (hgl w).trans (hbf w)
  have hFt (w : Ω) : F w ≤ 1 :=
    (ciInf_le (hLower w) 0).trans (hbd 0 w).2
  have hmF : AEMeasurable F P := AEMeasurable.iInf hm
  have hI : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const 1
  have hfI : Integrable F P := hI.mono' hmF.aestronglyMeasurable
    (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg ((hg0 w).trans (hgf w))]
      exact hFt w)
  have hgI : Integrable g P := hI.mono' hgm.aestronglyMeasurable
    (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hg0 w)]
      exact (hgf w).trans (hFt w))
  have hconv : Tendsto (fun n => ∫ w, f n w ∂P) atTop (𝓝 (∫ w, F w ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun n => (hm n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (hbd n w).1]
        exact (hbd n w).2)
      hI (Eventually.of_forall fun w => tendsto_atTop_ciInf (hanti w) (hLower w))
  have hEq : g =ᵐ[P] F :=
    (integral_eq_iff_of_ae_le hgI hfI (Eventually.of_forall hgf)).1
      (tendsto_nhds_unique hLim hconv)
  filter_upwards [hEq] with w hw
  exact le_antisymm ((hbf w).trans_eq hw.symm) (hgl w)
