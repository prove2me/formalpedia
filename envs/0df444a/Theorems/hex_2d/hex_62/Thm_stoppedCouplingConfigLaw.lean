-- Prove2me | Theorems.hex_2d.hex_62.Thm_stoppedCouplingConfigLaw
-- name    : stoppedCouplingConfigLaw
-- status  : Open
-- author  : @WillR
-- created : 2026-12-03T08:40:07.561232+00:00
-- url     : https://prove2.me/theorems/2d627732-5759-5eec-a10b-b92c60e1d58e
-- title:
--   stoppedCouplingConfigLaw
-- statement:
--   Automatically extracted helper theorem stoppedCouplingConfigLaw from oversized parent candidate 83622487e50dadcb8858016a9d085bdcdca83c60ae829fbc5dbc644f61649972.
-- source:
--   candidate-decomposition:8c62e710-e4a2-5833-b9b8-0e93bd654d47:83622487e50dadcb8858016a9d085bdcdca83c60ae829fbc5dbc644f61649972

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem stoppedCouplingConfigLaw
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (life : Ω → WithTop NNReal)
    (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hConfig : Measurable config)
    (Q : Measure (Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
      Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2)))
    (hLifeTop : ∀ᵐ w ∂P, life w = ⊤)
    (hRestrict : ∀ᵐ z ∂Q,
      z.2.2.2 = z.1.restrict
        {a : NNReal × ExcursionMarkV2 | (a.1 : WithTop NNReal) < z.2.1})
    (hMap : Measure.map (fun w => (life w, term w, config w)) P =
      Measure.map (fun z : Measure (NNReal × ExcursionMarkV2) × WithTop NNReal ×
        Option ExcursionMarkV2 × Measure (NNReal × ExcursionMarkV2) => z.2) Q) :
    Measure.map config P = Measure.map (fun z => z.1) Q := by sorry
