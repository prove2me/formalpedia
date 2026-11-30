-- Prove2me | Theorems.hex_1d.hex_0a.Thm_Formalism_MainNotions_ColumnSystems_Pf_natPartSum
-- name    : Formalism.MainNotions.ColumnSystems.Pf.natPartSum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:59:45.382141+00:00
-- url     : https://prove2.me/theorems/1d0aa53e-7e60-5078-97e6-0e805ce99fed
-- title:
--   Pf: nat Part Sum
-- statement:
--   The Pf construction uses the nat Part Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/LogLeOfLeSq.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/LogLeOfLeSq.lean#L16-L20

import Definitions.hex_33.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_FTDefs
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
import Definitions.hex_c5.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LogLeOfLeSq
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

theorem Formalism.MainNotions.ColumnSystems.Pf.natPartSum {n' : ℕ} (TT : Finset (Fin n')) (h2 : 2 ≤ numSeg TT) (g : Fin n' → ℕ) :
    ∑ s ∈ TT, g s = ∑ j, (g (segNext TT j) + ∑ i, g (segPos TT j i)) := by sorry
