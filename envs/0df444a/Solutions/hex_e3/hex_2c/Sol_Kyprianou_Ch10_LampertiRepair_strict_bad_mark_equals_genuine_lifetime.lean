-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.strict_bad_mark_equals_genuine_lifetime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:52:42.356376+00:00
-- url     : https://prove2.me/submissions/110c91bb-5a24-471a-bb93-13d0d0b06942

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} (X : Time → Ω → ℝ) (ζ : Ω → Mass) (w : Ω)
    (hX : ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) :
    let p : Time → ℝ × ℝ := fun t => encodeKilled (Killing.atLifetime X ζ t w)
    let bad : Set (ℝ × ℝ) := {v | v.2 ≠ 0 ∨ v.1 < 0}
    sInf {t : Mass | t ≠ ⊤ ∧ p t.toNNReal ∈ bad} =
      Killing.firstLifetime (Levy.firstStrictNegative X) ζ w ∧
    ∀ (t : Time) (a : Mass), p t ∈ bad → (t : Mass) < a →
      ∃ q : ℚ, (Real.toNNReal (q : ℝ) : Mass) < a ∧ p (Real.toNNReal (q : ℝ)) ∈ bad := by
  let p : Time → ℝ × ℝ := fun t => encodeKilled (Killing.atLifetime X ζ t w)
  let bad : Set (ℝ × ℝ) := {v | v.2 ≠ 0 ∨ v.1 < 0}
  let S := {t : Mass | t ≠ ⊤ ∧ p t.toNNReal ∈ bad}
  have hb (t : Time) : p t ∈ bad ↔ ζ w ≤ (t : Mass) ∨ X t w < 0 := by
    by_cases h : (t : Mass) < ζ w
    · simp [p,Killing.atLifetime,h,encodeKilled,bad,not_le.mpr h]
    · simp [p,Killing.atLifetime,h,encodeKilled,bad,le_of_not_gt h]
  refine ⟨?_,?_⟩
  · change sInf S = min (Levy.firstStrictNegative X w) (ζ w)
    apply le_antisymm
    · apply le_min
      · apply le_sInf
        intro u hu
        exact sInf_le ⟨hu.1,(hb _).mpr (Or.inr hu.2)⟩
      · by_cases hζ : ζ w = ⊤
        · rw [hζ]; exact le_top
        · exact sInf_le ⟨hζ,(hb _).mpr (Or.inl (by rw [ENNReal.coe_toNNReal hζ]))⟩
    · apply le_sInf
      intro u hu
      rcases (hb _).mp hu.2 with h | h
      · exact (min_le_right _ _).trans (by rwa [ENNReal.coe_toNNReal hu.1] at h)
      · exact (min_le_left _ _).trans (sInf_le ⟨hu.1,h⟩)
  · intro t a ht ha
    have H₁ : ∀ᶠ s : Time in nhdsWithin t (Ici t), (s : Mass) < a :=
      nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds ha))
    have H₂ : ∀ᶠ s : Time in nhdsWithin t (Ici t), p s ∈ bad := by
      rcases (hb t).mp ht with h | h
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hb s).mpr (Or.inl (h.trans (ENNReal.coe_le_coe.mpr hs)))
      · filter_upwards [(hX t).eventually (gt_mem_nhds h)] with s hs
        exact (hb s).mpr (Or.inr hs)
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp (H₁.and H₂)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ)+ε by linarith)
    let r := Real.toNNReal (q : ℝ)
    have hr : (r : ℝ) = q := Real.coe_toNNReal _ (t.coe_nonneg.trans hq.le)
    have hrt : t ≤ r := by rw [← NNReal.coe_le_coe,hr]; exact hq.le
    have hdist : r ∈ Metric.ball t ε := by
      rw [Metric.mem_ball,NNReal.dist_eq,hr,abs_of_nonneg (sub_nonneg.mpr hq.le)]
      linarith
    exact ⟨q,hball ⟨hdist,hrt⟩⟩
