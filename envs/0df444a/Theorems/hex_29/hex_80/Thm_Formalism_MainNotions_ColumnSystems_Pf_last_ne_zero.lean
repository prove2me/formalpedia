-- Prove2me | Theorems.hex_29.hex_80.Thm_Formalism_MainNotions_ColumnSystems_Pf_last_ne_zero
-- name    : Formalism.MainNotions.ColumnSystems.Pf.last_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:06:47.16991+00:00
-- url     : https://prove2.me/theorems/2980fccd-0f21-5030-9894-40930d1ea837
-- title:
--   Pf: last ne zero
-- statement:
--   The Pf construction uses the last ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FinrankTensor.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FinrankTensor.lean#L98-L102

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_59.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FinrankTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.last_ne_zero {m : ℕ} (hm : 1 ≤ m) : Fin.last m ≠ 0 := by sorry
