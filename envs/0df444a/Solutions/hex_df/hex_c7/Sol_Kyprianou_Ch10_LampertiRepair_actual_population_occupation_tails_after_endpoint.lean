-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_population_occupation_tails_after_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:12:30.571303+00:00
-- url     : https://prove2.me/submissions/06af3242-4bb8-44fe-9d24-2c306182f504

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} (Y : Time → Ω → Mass) (w : Ω) (b : Time)
    (hAbs : ∀ t ≥ b, Y t w = Y b w) :
    let A := Clock.occupation Y w
    (Y b w = 0 → ∀ t ≥ b, A t = A b) ∧
      (Y b w = ⊤ → ∀ t > b, A t = ⊤) := by
  let f (s : ℝ) := Y s.toNNReal w
  have hPartition (t : Time) (ht : b ≤ t) :
      Icc (0:ℝ) (t:ℝ) = Icc (0:ℝ) (b:ℝ) ∪ Ioc (b:ℝ) (t:ℝ) := by
    ext x
    constructor
    · rintro ⟨hx,hxt⟩
      by_cases h : x ≤ (b:ℝ)
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨lt_of_not_ge h,hxt⟩
    · rintro (⟨hx,hxb⟩|⟨hbx,hxt⟩)
      · exact ⟨hx,hxb.trans (NNReal.coe_le_coe.mpr ht)⟩
      · exact ⟨b.coe_nonneg.trans hbx.le,hxt⟩
  have hSpl (t : Time) (ht : b ≤ t) :
      Clock.occupation Y w t = Clock.occupation Y w b +
        ∫⁻ s in Ioc (b:ℝ) (t:ℝ), f s ∂volume := by
    change (∫⁻ s in Icc (0:ℝ) (t:ℝ), f s ∂volume) =
      (∫⁻ s in Icc (0:ℝ) (b:ℝ), f s ∂volume) + _
    rw [hPartition t ht,lintegral_union measurableSet_Ioc]
    exact Set.disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2
  have hF (t : Time) (s : ℝ) (hs : s ∈ Ioc (b:ℝ) (t:ℝ)) : f s = Y b w := by
    apply hAbs
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (b.coe_nonneg.trans hs.1.le)]
    exact hs.1.le
  constructor
  · intro h t ht
    rw [hSpl t ht]
    have H : (∫⁻ s in Ioc (b:ℝ) (t:ℝ), f s ∂volume) = 0 := by
      rw [← lintegral_zero]
      exact setLIntegral_congr_fun measurableSet_Ioc (fun s hs => (hF t s hs).trans h)
    rw [H,add_zero]
  · intro h t ht
    rw [hSpl t ht.le]
    have H : (∫⁻ s in Ioc (b:ℝ) (t:ℝ), f s ∂volume) = ⊤ := by
      calc
        _ = ∫⁻ _ in Ioc (b:ℝ) (t:ℝ), (⊤ : Mass) ∂volume :=
          setLIntegral_congr_fun measurableSet_Ioc (fun s hs => (hF t s hs).trans h)
        _ = ⊤ := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc,
            ENNReal.top_mul (ENNReal.ofReal_pos.mpr
              (sub_pos.mpr (NNReal.coe_lt_coe.mpr ht))).ne']
    rw [H,add_top]
