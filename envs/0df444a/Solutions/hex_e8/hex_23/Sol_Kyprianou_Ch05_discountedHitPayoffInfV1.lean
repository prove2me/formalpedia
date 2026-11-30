-- Prove2me | solution 1 for Kyprianou.Ch05.discountedHitPayoffInfV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:49:43.520687+00:00
-- url     : https://prove2.me/submissions/6687b7b6-4002-4fa1-b85d-d5543d3718d3

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Monotone
open Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A positive-time discounted hitting payoff equals the discount at the infimum of all positive hitting times, including the zero payoff for an empty hit set. In the nonempty case continuity of the discount and closure membership of the infimum supply the lower bound. -/
theorem solution
    (f : ℝ≥0 → ℝ) (x : ℝ) :
    (⨆ t : Ioi (0 : ℝ≥0),
      if f t = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0) =
      (let T := sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ f t = x})
       if T = ⊤ then 0 else ENNReal.ofReal (Real.exp (-((T.untopD 0 : ℝ≥0) : ℝ)))) := by
  classical
  let S : Set ℝ≥0 := {t | 0 < t ∧ f t = x}
  let G : ℝ≥0 → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-(t : ℝ)))
  let B := ⨆ t : Ioi (0 : ℝ≥0), if f t = x then G t else 0
  change B = if sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' S) = ⊤
    then 0 else G ((sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' S)).untopD 0)
  by_cases hs : S.Nonempty
  · have hbb : BddBelow S := ⟨0, fun _ _ => zero_le⟩
    rw [← WithTop.coe_sInf' hs hbb]
    simp only [WithTop.coe_ne_top, if_false, WithTop.untopD_coe]
    have hg : Continuous G :=
      ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp NNReal.continuous_coe.neg)
    have hanti : Antitone G := fun a b hab =>
      ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hab)))
    apply le_antisymm
    · apply iSup_le
      intro t
      split_ifs with ht
      · exact hanti (csInf_le hbb ⟨t.property, ht⟩)
      · exact bot_le
    · have hS : S ⊆ G ⁻¹' Iic B := by
        intro t ht
        change G t ≤ B
        have h := le_iSup (fun u : Ioi (0 : ℝ≥0) =>
          if f u = x then G u else 0) ⟨t, ht.1⟩
        simpa [ht.2] using h
      exact (closure_minimal hS (isClosed_Iic.preimage hg)) (csInf_mem_closure hs hbb)
  · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hs
    rw [he, image_empty, sInf_empty, if_pos rfl]
    apply le_antisymm _ bot_le
    apply iSup_le
    intro t
    have hn : f t ≠ x := fun h => hs ⟨t, t.property, h⟩
    simp [hn]

