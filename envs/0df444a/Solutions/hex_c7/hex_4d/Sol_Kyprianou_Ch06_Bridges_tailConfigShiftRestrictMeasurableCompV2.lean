-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailConfigShiftRestrictMeasurableCompV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:07:57.619116+00:00
-- url     : https://prove2.me/submissions/7f6e6b1c-526b-4856-ab3d-f447c7ddb3fa

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution (O : Type) [MeasurableSpace O]
    (cfg : O → Measure (NNReal × Kyprianou.Ch06.ExcursionMarkV2))
    (hcfg : Measurable cfg) (s : NNReal) :
    Measurable (fun w : O => ((cfg w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2))) := by
  have hS : MeasurableSet {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} := by
    have h1 : MeasurableSet (Set.Ioi s : Set NNReal) := measurableSet_Ioi
    have hEq : {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} = (Set.Ioi s) ×ˢ (Set.univ : Set Kyprianou.Ch06.ExcursionMarkV2) := by
      ext a
      simp
    rw [hEq]
    exact h1.prod MeasurableSet.univ
  have hf : Measurable (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2)) := by
    apply Measurable.prodMk
    · exact measurable_fst.sub measurable_const
    · exact measurable_snd
  apply MeasureTheory.Measure.measurable_of_measurable_coe
  intro t ht
  have hfT : MeasurableSet ((fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' t) := hf ht
  have hInter : MeasurableSet (((fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' t) ∩ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}) := hfT.inter hS
  have hEq2 : ∀ w : O, (((cfg w).restrict {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2))) t = cfg w (((fun a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' t) ∩ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1}) := by
    intro w
    rw [Measure.map_apply hf ht]
    exact Measure.restrict_apply hfT
  simp_rw [hEq2]
  exact (MeasureTheory.Measure.measurable_coe hInter).comp hcfg
