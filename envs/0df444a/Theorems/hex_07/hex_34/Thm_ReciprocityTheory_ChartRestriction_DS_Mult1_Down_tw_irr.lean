-- Prove2me | Theorems.hex_07.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Down_tw_irr
-- name    : ReciprocityTheory.ChartRestriction.DS.Mult1.Down.tw_irr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:36:24.331023+00:00
-- url     : https://prove2.me/theorems/0734d33c-e6cf-5df7-b7ba-d3dbacb79ad2
-- title:
--   Down: tw irr
-- statement:
--   The Down construction uses the tw irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/LocalSquareIntegrableKFinite.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/MultiplicityDescent/LocalSquareIntegrableKFinite.lean#L24-L29

import Definitions.hex_03.hex_83.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_BeIntegrable
import Definitions.hex_cf.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_JToSetting
import Definitions.hex_e2.hex_5d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MultiplicityDescent_LocalSquareIntegrableKFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.Down
open ReciprocityTheory.ChartRestriction.DS.Mult1 Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1.BeEquiv ReciprocityTheory.ChartRestriction.DS.Mult1.Fold
  ReciprocityTheory.ChartRestriction.DS.Mult1.SquareIntegrabilityOnOrbit
variable {k r : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Mat k r → (H →L[ℂ] H)} {t : Mat k r}

theorem ReciprocityTheory.ChartRestriction.DS.Mult1.Down.tw_irr (hσ : Formalism.MainNotions.S.IsIrredOn (GV k r) σ) (ht : t ∈ GV k r) :
    Formalism.MainNotions.S.IsIrredOn (GV k r) (fun g => σ (t * g * t⁻¹)) := by sorry
