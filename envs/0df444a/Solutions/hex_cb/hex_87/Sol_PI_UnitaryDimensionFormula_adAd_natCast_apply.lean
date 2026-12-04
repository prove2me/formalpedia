-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.adAd_natCast_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:00:47.798617+00:00
-- url     : https://prove2.me/submissions/6cabe696-57e1-445c-9b25-c62bac8b0a5a

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_d4.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDAdP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open NumberField IsDedekindDomain
open PI PI.UnitaryDimensionFormula
variable {F : Type} [Field F] [NumberField F]
namespace PI.UnitaryDimensionFormula
theorem _root_.solution (g : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    (g : FiniteAdeleRing (𝓞 F) F) v = (g : v.adicCompletion F) :=
  map_natCast (Formalism.UG.evalV F v) g
end PI.UnitaryDimensionFormula
