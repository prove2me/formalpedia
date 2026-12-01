-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalInterEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:00:08.052765+00:00
-- url     : https://prove2.me/submissions/0676ff6f-fc7c-4c7f-88cf-5523960d9a6d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_ff.hex_d9.Thm_Kyprianou_Ch06_Bridges_survivalAddFactorV2
import Theorems.hex_6b.hex_cd.Thm_Kyprianou_Ch06_Bridges_survivalSetMonoV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (life : Omega → WithTop NNReal) (q : Real)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} = ENNReal.ofReal (Real.exp (-q * (s : Real))))
    (s t : NNReal) :
    P ({w | ((s + t : NNReal) : WithTop NNReal) < life w} ∩ {w | (s : WithTop NNReal) < life w}) = P {w | (s : WithTop NNReal) < life w} * ENNReal.ofReal (Real.exp (-q * (t : Real))) := by
  have hsub : {w : Omega | ((s + t : NNReal) : WithTop NNReal) < life w} ⊆ {w : Omega | (s : WithTop NNReal) < life w} :=
    Kyprianou.Ch06.Bridges.survivalSetMonoV2 life s t
  have hinter : {w : Omega | ((s + t : NNReal) : WithTop NNReal) < life w} ∩ {w : Omega | (s : WithTop NNReal) < life w} = {w : Omega | ((s + t : NNReal) : WithTop NNReal) < life w} :=
    Set.inter_eq_self_of_subset_left hsub
  rw [hinter]
  exact Kyprianou.Ch06.Bridges.survivalAddFactorV2 P life q hSurv s t
