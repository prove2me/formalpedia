-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.infinite_first_moment_far_tail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:59:34.228738+00:00
-- url     : https://prove2.me/submissions/e42785a2-e478-4e60-8db2-7c22db801387

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (hm : ¬ LoeffenRenaud2010.finiteMean ν)
    (hν : ν (Iic (-1 : ℝ)) < ⊤) (M : ℝ) (hM : 1 ≤ M) :
    (∫⁻ y in Iic (-M), ENNReal.ofReal (-y) ∂ν) = ⊤ := by
  have H : (∫⁻ y in Iic (-1 : ℝ), ENNReal.ofReal (-y) ∂ν) = ⊤ :=
    not_lt_top_iff.mp hm
  let A := Iic (-M)
  let B := Ioc (-M) (-1)
  have hU : A ∪ B = Iic (-1 : ℝ) := by
    ext y
    simp only [A,B,mem_union,mem_Iic,mem_Ioc]
    constructor
    · rintro (ha|hb)
      · linarith
      · exact hb.2
    · intro hy
      exact (le_or_gt y (-M)).imp_right fun hh => ⟨hh,hy⟩
  have hDis : Disjoint A B := by
    rw [Set.disjoint_left]
    exact fun _ ha hb => not_lt_of_ge ha hb.1
  have hB : (∫⁻ y in B, ENNReal.ofReal (-y) ∂ν) < ⊤ := by
    have H' : (∫⁻ y in B, ENNReal.ofReal (-y) ∂ν) ≤ ∫⁻ _ in B, ENNReal.ofReal M ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := ν) (show MeasurableSet B from measurableSet_Ioc)] with y hy
      exact ENNReal.ofReal_le_ofReal (by linarith [hy.1])
    have hBfin : ν B < ⊤ := (measure_mono Ioc_subset_Iic_self).trans_lt hν
    apply H'.trans_lt
    rw [lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBfin
  rw [← hU,lintegral_union (show MeasurableSet B from measurableSet_Ioc) hDis] at H
  exact (ENNReal.add_eq_top.mp H).resolve_right hB.ne
