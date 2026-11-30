-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bertSelectNegativeCutoffsUniformRetention
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:36:03.772287+00:00
-- url     : https://prove2.me/submissions/727ca407-04fc-468b-854c-057ff1dc349e

import Theorems.hex_b3.hex_61.Thm_Kyprianou_Ch06_WorkerA_bertNegativeCutoffRetainsCappedMoment
import Theorems.hex_0a.hex_ed.Thm_Kyprianou_Ch06_WorkerA_bertDiscardedSmallMarkMomentArbitrarilySmall
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- Select negative cutoffs uniformly retaining at least half the capped moment above the positive cutoff. -/
theorem solution (mu : Measure Real)
    (hfin : ∀ x > 0, (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu) < ⊤)
    (hpos : ∀ x > 0, 0 < (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu))
    (e : Nat → Real) (he : ∀ n, 0 < e n) (he0 : Tendsto e atTop (𝓝 0)) :
    ∃ d : Nat → Real, (∀ n, 0 < d n ∧ d n ≤ e n) ∧
      Tendsto d atTop (𝓝 0) ∧
      ∀ n x, e n ≤ x →
        (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu).toReal / 2 ≤
          (∫⁻ u in Ici (d n), ENNReal.ofReal (min x u) ∂mu).toReal := by
  let A (x : Real) := ∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂mu
  have hsmall : (∫⁻ u in Ioo (0 : Real) 1, ENNReal.ofReal u ∂mu) < ⊤ := by
    calc
      _ = ∫⁻ u in Ioo (0 : Real) 1, ENNReal.ofReal (min 1 u) ∂mu := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro u hu
        simp [min_eq_right hu.2.le]
      _ ≤ A 1 := lintegral_mono_set Ioo_subset_Ioi_self
      _ < ⊤ := hfin 1 zero_lt_one
  have hd (n : Nat) : ∃ z : Real, 0 < z ∧ z ≤ e n ∧
      (∫⁻ u in Ioo (0 : Real) z, ENNReal.ofReal u ∂mu).toReal ≤ (A (e n)).toReal / 2 := by
    have hA : 0 < (A (e n)).toReal :=
      ENNReal.toReal_pos (ne_of_gt (hpos _ (he n))) (hfin _ (he n)).ne
    let C := ENNReal.ofReal ((A (e n)).toReal / 2)
    have hC : 0 < C := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨z,hz,hze,hm⟩ :=
      Kyprianou.Ch06.WorkerA.bertDiscardedSmallMarkMomentArbitrarilySmall mu hsmall (e n) (he n) C hC
    refine ⟨z,hz,hze,?_⟩
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    simpa [C,ENNReal.toReal_ofReal (by positivity : 0 ≤ (A (e n)).toReal/2)] using hh
  choose d hd hde hm using hd
  refine ⟨d,fun n => ⟨hd n,hde n⟩,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he0
      (fun n => (hd n).le) hde
  · intro n x hx
    exact Kyprianou.Ch06.WorkerA.bertNegativeCutoffRetainsCappedMoment mu
      (e n) (d n) (he n) (hd n) (hde n) hfin (hm n) x hx
