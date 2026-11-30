-- Prove2me | Theorems.hex_37.hex_2d.Thm_Formalism_MainNotions_ColumnSystems_Pf_ratio_one
-- name    : Formalism.MainNotions.ColumnSystems.Pf.ratio_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:23:38.393563+00:00
-- url     : https://prove2.me/theorems/372dd46e-267f-54fd-bec4-c8d6cdb560b6
-- title:
--   Pf: ratio one
-- statement:
--   The Pf construction uses the ratio one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FinrankTensor.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FinrankTensor.lean#L42-L47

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

theorem Formalism.MainNotions.ColumnSystems.Pf.ratio_one {n : ℕ} {i j : Fin n} (h : i < j) (x : ℚ) :
    (x - x + ((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) / (((j : ℕ) : ℚ) - ((i : ℕ) : ℚ)) = 1 := by sorry
