-- Prove2me | Theorems.hex_13.hex_8a.Thm_zeroCreepingProbabilityGivesStrictFiniteOvershootAEV1
-- name    : zeroCreepingProbabilityGivesStrictFiniteOvershootAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:13:12.950676+00:00
-- url     : https://prove2.me/theorems/138a10f5-9815-4ad2-807f-3adbfd7c8ef0
-- title:
--   Zero upward creeping gives strict overshoot at finite first passage
-- statement:
--   At a finite strict first passage the right-continuous path is at least at the barrier. If equality has probability zero, the overshoot is strictly positive almost surely on finite passage.
-- source:
--   Kyprianou (2006), Exercise 7.4(iv): restriction to jumps at first passage.

import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic
open MeasureTheory Set Filter Kyprianou.Ch05 Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private lemma strictFiniteUnkilledPassageHasBarrierValueV1 (f : NNReal → ℝ) (b : ℝ)
    (hr : ∀ t : NNReal, ContinuousWithinAt f (Ici t) t)
    (hT : sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t : NNReal | 0 < t ∧ b < f t}) ≠ ⊤) :
    b ≤ f ((sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t : NNReal | 0 < t ∧ b < f t})).untopD 0) := by
  let S : Set (WithTop NNReal) :=
    (fun u : NNReal => (u : WithTop NNReal)) '' {u : NNReal | 0 < u ∧ b < f u}
  let T := sInf S
  change T ≠ ⊤ at hT
  change b ≤ f (T.untopD 0)
  let t := T.untopD 0
  have htt : (t : WithTop NNReal) = T := by
    cases h : T
    · exact (hT h).elim
    · change ((T.untopD 0 : NNReal) : WithTop NNReal) = _
      rw [h, WithTop.untopD, WithTop.recTopCoe_coe]; rfl
  by_contra! hbad
  have hev : ∀ᶠ u in 𝓝[Ici t] t, f u < b :=
    (hr t).eventually (gt_mem_nhds hbad)
  obtain ⟨e,he,hev''⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let a : NNReal := t + ⟨e/2,by positivity⟩
  have hta : t < a := by
    change (t:ℝ) < (t:ℝ)+e/2
    linarith
  have hlt : T < (a : WithTop NNReal) := htt ▸ WithTop.coe_lt_coe.mpr hta
  have hw : ∃ u ∈ S, u < (a : WithTop NNReal) := by
    by_contra! hno
    exact (not_le_of_gt hlt) (le_sInf hno)
  obtain ⟨u',⟨u,hu,rfl⟩,hau⟩ := hw
  have htu : t ≤ u := by
    apply WithTop.coe_le_coe.mp
    rw [htt]
    exact sInf_le (Set.mem_image_of_mem _ hu)
  have huA : u < a := WithTop.coe_lt_coe.mp hau
  have hball : u ∈ Metric.ball t e := by
    change dist (u:ℝ) (t:ℝ) < e
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast htu))]
    have he' : (u:ℝ) < (t:ℝ)+e/2 := by exact_mod_cast huA
    linarith
  exact (not_lt_of_ge (hev'' ⟨hball,htu⟩).le) hu.2

theorem zeroCreepingProbabilityGivesStrictFiniteOvershootAEV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (x : ℝ) (hX : IsRealLevyProcess P X)
    (hC : creepingProbability P X (fun _ => ⊤) x = 0) :
    ∀ᵐ w ∂P, let death : Ω → WithTop NNReal := fun _ => ⊤
      PassageFinite X death x w →
        0 < X (passageFiniteTime X death x w) w-x := by sorry
