-- Prove2me | Theorems.hex_0c.hex_9a.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_pLocal
-- name    : Formalism.MainNotions.flipOneThree.Pf.RS.pLocal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:56:54.909488+00:00
-- url     : https://prove2.me/theorems/0c9a2c7e-fab6-531b-b525-86673923e028
-- title:
--   RS: p Local
-- statement:
--   The RS construction uses the p Local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SingleWeightOfModelIdentification.lean#L22-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/SingleWeightOfModelIdentification.lean#L22-L43

import Definitions.hex_39.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SingleWeightLatticeComparison
import Definitions.hex_95.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_HarProjEqZeroIff
import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_91.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SingleWeightOfModelIdentification
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility Formalism.CountingSumsFrames MvPolynomial

theorem Formalism.MainNotions.flipOneThree.Pf.RS.pLocal {p n' : ℕ} (R : RS p n') : PLocal R.Ov.toSubring p := by sorry
