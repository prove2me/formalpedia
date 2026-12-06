-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianNoPriorRewardV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T20:24:14.662738+00:00
-- url     : https://prove2.me/submissions/eca2db67-2e12-464f-9bc9-79748df14e5b

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Mathlib.Probability.Distributions.Exponential
import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch09.B1

/-- Before the source's actual first strict drawdown, the clock payoff
is zero. The contact-time singleton is null for the exponential clock,
so discarding the full pre-contact interval loses no reward. -/
theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω) (q x z : ℝ)
    (hq : 0 < q) (T : ℝ≥0)
    (hT : firstStrictReflectedAbove X x z w = (T : WithTop ℝ≥0))
    (K : ℝ → ℝ≥0∞)
    (hK : ∀ t > 0, K t = if z <
      max x (sSup ((fun u : ℝ≥0 => X u w) '' Icc 0 t.toNNReal)) - X t.toNNReal w
      then ENNReal.ofReal (Real.exp (max x (sSup ((fun u : ℝ≥0 => X u w) '' Icc 0 t.toNNReal))))
      else 0) :
    (∫⁻ t in Ioi (T : ℝ), K t ∂expMeasure q) = ∫⁻ t, K t ∂expMeasure q := by
  let ν := expMeasure q
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hq
  have hP : ν (Ioi 0) = 1 := by
    simpa [ν] using AvramDividend.Classical.avram_ws01e_b_expMeasure_strict_survival_real q 0 hq le_rfl
  have hPos : ∀ᵐ t ∂ν, 0 < t := by
    apply (ae_iff).2
    change ν (Ioi 0)ᶜ = 0
    exact (prob_compl_eq_zero_iff measurableSet_Ioi).2 hP
  have hAtom : ν {(T : ℝ)} = 0 := by
    exact (withDensity_absolutelyContinuous _ _)
      ((measure_singleton (μ := (volume : Measure ℝ)) (T : ℝ)))
  have hNe : ∀ᵐ t ∂ν, t ≠ (T : ℝ) := by
    apply (ae_iff).2
    simpa only [not_not, setOf_eq_eq_singleton] using hAtom
  have hNo (t : ℝ) (ht : 0 < t) (htT : t < (T : ℝ)) : K t = 0 := by
    rw [hK t ht, if_neg]
    intro he
    have ht0 : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
    have hLe : firstStrictReflectedAbove X x z w ≤ (t.toNNReal : WithTop ℝ≥0) :=
      sInf_le ⟨t.toNNReal, ht0, he, rfl⟩
    rw [hT] at hLe
    have hLe' := NNReal.coe_le_coe.mpr (WithTop.coe_le_coe.mp hLe)
    rw [Real.coe_toNNReal _ ht.le] at hLe'
    exact (not_lt_of_ge hLe') htT
  have hZero : ∀ᵐ t ∂ν.restrict (Ioi (T : ℝ))ᶜ, K t = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioi.compl]
    filter_upwards [hPos,hNe] with t ht hn htT
    have hl : t ≤ (T : ℝ) := le_of_not_gt htT
    exact hNo t ht (lt_of_le_of_ne hl hn)
  have hL : (∫⁻ t in (Ioi (T : ℝ))ᶜ, K t ∂ν) = 0 := by
    rw [lintegral_congr_ae hZero, lintegral_zero]
  have he := lintegral_add_compl K (μ := ν) (measurableSet_Ioi (a := (T : ℝ)))
  rw [hL, add_zero] at he
  exact he
