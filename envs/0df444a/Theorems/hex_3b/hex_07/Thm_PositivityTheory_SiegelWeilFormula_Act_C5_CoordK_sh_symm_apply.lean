-- Prove2me | Theorems.hex_3b.hex_07.Thm_PositivityTheory_SiegelWeilFormula_Act_C5_CoordK_sh_symm_apply
-- name    : PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.sh_symm_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:56:48.43254+00:00
-- url     : https://prove2.me/theorems/3b077c61-4c5c-5dcd-9e60-ce478861b029
-- title:
--   Coord K: sh symm apply
-- statement:
--   The Coord K construction uses the sh symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/CountableProdSub.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RationalCoordinates/RationalCoordinateCountability/CountableProdSub.lean#L62-L63

import Definitions.hex_87.hex_d0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_VaddInvBotProd
import Definitions.hex_94.hex_54.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RationalCoordinates_RationalCoordinateCountability_CountableProdSub
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Pointwise
open MeasureTheory
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C5 PositivityTheory.SiegelWeilFormula.Act.C5.CoordK
variable {U N Z N' : Type} [AddCommGroup U] [AddCommGroup N] [AddCommGroup Z] [AddCommGroup N']
  [MeasurableSpace U] [MeasurableSpace N] [MeasurableSpace Z] [MeasurableSpace N']
  [MeasurableAdd₂ U] [MeasurableAdd₂ N] [MeasurableAdd₂ Z] [MeasurableAdd₂ N'] [MeasurableNeg Z] [MeasurableSub₂ Z]

theorem PositivityTheory.SiegelWeilFormula.Act.C5.CoordK.sh_symm_apply {τ : U × N' → Z} (hτ : Measurable τ) (w : N' × (U × Z)) :
    (sh τ hτ).symm w = (w.1, (w.2.1, w.2.2 - τ (w.2.1, w.1))) := by sorry
