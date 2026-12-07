-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.strict_interior_positive_from_immediate_shifted_entry
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T19:20:41.020697+00:00
-- url     : https://prove2.me/submissions/d4ac8da7-ddcf-47d2-8aac-725812d7d0b4

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (X : Time → Ω → ℝ)
    (P : Measure Ω) (Q : Measure (Time → ℝ)) [IsProbabilityMeasure Q]
    (θ : Ω → Mass) (c : (Time → ℝ) → Mass) (hc : Measurable c)
    (hC : ∀ p : Time → ℝ, (∀ t, ContinuousWithinAt p (Ici t) t) →
      c p = Levy.firstStrictNegative (fun t (_ : Unit) => p t) ())
    (hR : ∀ w a r, ContinuousWithinAt (fun t => X (a+t) w) (Ici r) r)
    (hShift : ∀ (w : Ω) (a : Time), (∀ r < a, 0 ≤ X r w) →
      Levy.firstStrictNegative X w =
        (a : Mass) + Levy.firstStrictNegative (fun t => X (a+t)) w)
    (hGood : ∀ᵐ p ∂Q, c (fun t => -(p t)) = 0)
    (hFact :
      let A := {w | θ w < Levy.firstStrictNegative X w ∧ X (θ w).toNNReal w = 0}
      let V := fun w t => X (θ w).toNNReal w - X ((θ w).toNNReal+t) w
      ∀ C : Set (Time → ℝ), MeasurableSet C → P (A ∩ V ⁻¹' C) = P A * Q C) :
    ∀ᵐ w ∂P, θ w < Levy.firstStrictNegative X w → 0 < X (θ w).toNNReal w := by
  let A := {w | θ w < Levy.firstStrictNegative X w ∧ X (θ w).toNNReal w = 0}
  let V := fun w t => X (θ w).toNNReal w - X ((θ w).toNNReal+t) w
  let C := {p : Time → ℝ | c (fun t => -(p t)) = 0}
  have hCmeas : MeasurableSet C := (measurableSet_singleton (0 : Mass)).preimage
    (hc.comp (measurable_pi_lambda _ fun t => (measurable_pi_apply t).neg))
  have hCQ : Q C = 1 := (mem_ae_iff_prob_eq_one hCmeas).1 hGood
  have hEmpty : A ∩ V ⁻¹' C = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro w ⟨hw,hGo⟩
    let a := (θ w).toNNReal
    have ha : (a : Mass) = θ w := ENNReal.coe_toNNReal (ne_top_of_lt hw.1)
    have hPre (t : Time) (ht : t < a) : 0 ≤ X t w := by
      by_contra! h
      have hh : Levy.firstStrictNegative X w ≤ (t : Mass) :=
        sInf_le ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using h⟩
      exact hw.1.not_ge (hh.trans (ha ▸ ENNReal.coe_le_coe.mpr ht.le))
    have hE : (fun t => -(V w t)) = fun t => X (a+t) w := by
      funext t
      have h0 : X a w = 0 := hw.2
      simp [V,a,neg_sub,h0]
    change c (fun t => -(V w t)) = 0 at hGo
    rw [hE,hC _ (hR w a)] at hGo
    have H := hShift w a hPre
    change Levy.firstStrictNegative X w =
      (a : Mass) + Levy.firstStrictNegative (fun t (_ : Unit) => X (a+t) w) () at H
    rw [hGo,add_zero,ha] at H
    exact (ne_of_lt hw.1) H.symm
  have hNA : P A = 0 := by
    have H := hFact C hCmeas
    change P (A ∩ V ⁻¹' C) = P A * Q C at H
    rw [hEmpty,measure_empty,hCQ,mul_one] at H
    exact H.symm
  filter_upwards [show ∀ᵐ w ∂P, w ∉ A from ae_iff.mpr (by simpa using hNA)] with w hw hBefore
  by_contra! hZ
  have hn : 0 ≤ X (θ w).toNNReal w := by
    by_contra! h
    have hh : Levy.firstStrictNegative X w ≤ ((θ w).toNNReal : Mass) :=
      sInf_le ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using h⟩
    exact hBefore.not_ge (hh.trans_eq (ENNReal.coe_toNNReal (ne_top_of_lt hBefore)))
  exact hw ⟨hBefore,hZ.antisymm hn⟩
