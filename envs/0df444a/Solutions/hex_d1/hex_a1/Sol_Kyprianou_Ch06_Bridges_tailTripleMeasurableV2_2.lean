-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailTripleMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:48:16.56188+00:00
-- url     : https://prove2.me/submissions/5f7522be-b04d-4909-b188-73b6cff94068

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_0f.hex_a9.Thm_Kyprianou_Ch06_Bridges_tailRemainingLifeCompMeasurableV2
import Theorems.hex_79.hex_6c.Thm_Kyprianou_Ch06_Bridges_tailConfigComposeMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (term : Omega → Option ExcursionMarkV2) (hTerm : Measurable term)
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) :
    Measurable (fun w : Omega => ((if life w = ⊤ then (⊤ : WithTop NNReal) else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)))) :=
  (Kyprianou.Ch06.Bridges.tailRemainingLifeCompMeasurableV2 life hLife s).prodMk
    (hTerm.prodMk (Kyprianou.Ch06.Bridges.tailConfigComposeMeasurableV2 config hConfig s))
