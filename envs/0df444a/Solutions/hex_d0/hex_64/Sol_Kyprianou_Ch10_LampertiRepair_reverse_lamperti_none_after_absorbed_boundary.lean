-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.reverse_lamperti_none_after_absorbed_boundary
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T09:20:03.61355+00:00
-- url     : https://prove2.me/submissions/1bfdbf71-8a19-4149-8119-ee03aa396580

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false


theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (w : Ω)
    (b u : Time)
    (h : (∀ s ≥ b, Y.process s w = 0) ∨ (∀ s ≥ b, Y.process s w = ⊤))
    (hu : Clock.occupation Y.process w b ≤ (u : Mass)) :
    lampertiReverse Y w u = none := by
  have hmono : ∀ t : Time, t ≤ b → Clock.occupation Y.process w t ≤ Clock.occupation Y.process w b := by
    intro t ht
    unfold Clock.occupation
    exact lintegral_mono_set (Icc_subset_Icc_right (by exact_mod_cast ht))
  have hge : ∀ x : ℝ, (b : ℝ) < x → b ≤ x.toNNReal := by
    intro x hx
    have := Real.toNNReal_le_toNNReal hx.le
    rwa [Real.toNNReal_coe] at this
  rcases h with h0 | htop
  · have hA : ∀ t : Time, Clock.occupation Y.process w t ≤ (u : Mass) := by
      intro t
      rcases le_total t b with ht | ht
      · exact (hmono t ht).trans hu
      · refine le_trans ?_ hu
        unfold Clock.occupation
        have hz : ∫⁻ s in Ioc (b : ℝ) t, Y.process s.toNNReal w = 0 := by
          refine le_antisymm (le_trans (setLIntegral_mono' measurableSet_Ioc
            (g := fun _ => (0 : ℝ≥0∞)) (fun s hs => le_of_eq (h0 _ (hge s hs.1)))) (by simp)) zero_le
        calc ∫⁻ s in Icc (0:ℝ) t, Y.process s.toNNReal w
            ≤ ∫⁻ s in Icc (0:ℝ) b ∪ Ioc (b:ℝ) t, Y.process s.toNNReal w := by
              apply lintegral_mono_set
              intro s hs
              by_cases hsb : s ≤ b
              · exact Or.inl ⟨hs.1, hsb⟩
              · exact Or.inr ⟨lt_of_not_ge hsb, hs.2⟩
          _ ≤ (∫⁻ s in Icc (0:ℝ) b, Y.process s.toNNReal w) + ∫⁻ s in Ioc (b:ℝ) t, Y.process s.toNNReal w :=
              lintegral_union_le _ _ _
          _ = ∫⁻ s in Icc (0:ℝ) b, Y.process s.toNNReal w := by rw [hz, add_zero]
    have hempty : {t : ℝ≥0∞ | t ≠ ⊤ ∧ (u : Mass) < Clock.occupation Y.process w t.toNNReal} = ∅ := by
      ext t
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      exact hA _
    unfold lampertiReverse
    simp only [Clock.inverse, hempty, sInf_empty, if_true]
  · have hbig : ∀ t : Time, b < t → Clock.occupation Y.process w t = ⊤ := by
      intro t ht
      unfold Clock.occupation
      refine top_le_iff.1 ?_
      calc (⊤ : ℝ≥0∞) = ∫⁻ s in Ioc (b : ℝ) t, (⊤ : ℝ≥0∞) := by
            rw [setLIntegral_const, Real.volume_Ioc, ENNReal.top_mul]
            simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, sub_pos]
            exact_mod_cast ht
        _ ≤ ∫⁻ s in Ioc (b : ℝ) t, Y.process s.toNNReal w :=
            setLIntegral_mono' measurableSet_Ioc (fun s hs => le_of_eq (htop _ (hge s hs.1)).symm)
        _ ≤ ∫⁻ s in Icc (0 : ℝ) t, Y.process s.toNNReal w :=
            lintegral_mono_set (fun s hs => ⟨le_trans (NNReal.coe_nonneg b) hs.1.le, hs.2⟩)
    have hphi : Clock.inverse (Clock.occupation Y.process w) (u : Mass) = (b : ℝ≥0∞) := by
      unfold Clock.inverse
      apply le_antisymm
      · apply ENNReal.le_of_forall_pos_le_add
        intro ε hε _
        apply sInf_le
        refine ⟨ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩, ?_⟩
        have : ((b : ℝ≥0∞) + ε).toNNReal = b + ε := by rw [← ENNReal.coe_add, ENNReal.toNNReal_coe]
        rw [this, hbig _ (by simpa using hε)]
        exact ENNReal.coe_lt_top
      · apply le_sInf
        rintro t ⟨ht, hlt⟩
        by_contra hc
        push Not at hc
        have : t.toNNReal ≤ b := by
          have := ENNReal.toNNReal_mono ENNReal.coe_ne_top hc.le
          simpa using this
        exact absurd (lt_of_lt_of_le hlt ((hmono _ this).trans hu)) (lt_irrefl _)
    unfold lampertiReverse
    simp only [hphi, ENNReal.coe_ne_top, if_false, ENNReal.toNNReal_coe, htop b le_rfl, if_true]
