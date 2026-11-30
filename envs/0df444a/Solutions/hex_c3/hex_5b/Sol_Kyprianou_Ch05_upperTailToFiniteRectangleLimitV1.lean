-- Prove2me | solution 1 for Kyprianou.Ch05.upperTailToFiniteRectangleLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:01:50.213453+00:00
-- url     : https://prove2.me/submissions/a388f74f-b4b5-419f-a8a1-ba2dc21123d7

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- Convergence of upper tails implies finite rectangle mass convergence. -/
theorem solution {I : Type} (l : Filter I) (M : I → ProbabilityMeasure (Real × Real))
    (R : ProbabilityMeasure (Real × Real))
    (a A b c : Real) (ha : a < A)
    (h1 : Tendsto (fun i => ((M i : Measure (Real × Real)) (Ioi a ×ˢ Ico b c)).toReal)
      l (nhds (((R : Measure (Real × Real)) (Ioi a ×ˢ Ico b c)).toReal)))
    (h2 : Tendsto (fun i => ((M i : Measure (Real × Real)) (Ioi A ×ˢ Ico b c)).toReal)
      l (nhds (((R : Measure (Real × Real)) (Ioi A ×ˢ Ico b c)).toReal))) :
    Tendsto (fun i => M i (Ioc a A ×ˢ Ico b c)) l (nhds (R (Ioc a A ×ˢ Ico b c))) := by
  let S := Ioi a ×ˢ Ico b c
  let T := Ioi A ×ˢ Ico b c
  let V := Ioc a A ×ˢ Ico b c
  have hs : T ⊆ S := prod_mono (Ioi_subset_Ioi ha.le) Subset.rfl
  have ht : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ico
  have he : S \ T = V := by
    ext z
    simp only [S,T,V,Set.mem_sdiff,mem_prod,mem_Ioi,mem_Ioc,not_and]
    constructor
    · intro h
      exact ⟨⟨h.1.1,le_of_not_gt (fun hA => h.2 hA h.1.2)⟩,h.1.2⟩
    · intro h
      exact ⟨⟨h.1.1,h.2⟩,fun hA _ => (not_lt_of_ge h.1.2) hA⟩
  have hEq (N : ProbabilityMeasure (Real × Real)) :
      ((N : Measure (Real × Real)) V).toReal =
      ((N : Measure (Real × Real)) S).toReal - ((N : Measure (Real × Real)) T).toReal := by
    rw [← he,measure_sdiff hs ht.nullMeasurableSet (measure_ne_top _ _),
      ENNReal.toReal_sub_of_le (measure_mono hs) (measure_ne_top _ _)]
  apply NNReal.tendsto_coe.mp
  change Tendsto (fun i => ((M i : Measure (Real × Real)) V).toReal) l
    (nhds (((R : Measure (Real × Real)) V).toReal))
  rw [hEq R]
  exact (h1.sub h2).congr (fun i => (hEq (M i)).symm)
