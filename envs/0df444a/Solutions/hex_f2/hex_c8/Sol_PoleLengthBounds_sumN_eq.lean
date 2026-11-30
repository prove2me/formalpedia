-- Prove2me | solution 1 for PoleLengthBounds.sumN_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:41:43.403953+00:00
-- url     : https://prove2.me/submissions/ef1e84ff-3e2e-444f-9d41-15321d41dd94

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_84.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_HasseVan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds
namespace PoleLengthBounds
theorem _root_.solution {σ : Type*} (β : σ →₀ ℕ) : (β.sum fun _ n => n) = Finsupp.degree β := rfl
end PoleLengthBounds
