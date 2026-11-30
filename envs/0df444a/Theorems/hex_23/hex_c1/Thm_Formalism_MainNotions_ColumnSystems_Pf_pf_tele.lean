-- Prove2me | Theorems.hex_23.hex_c1.Thm_Formalism_MainNotions_ColumnSystems_Pf_pf_tele
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pf_tele
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:11:50.727509+00:00
-- url     : https://prove2.me/theorems/23c1c283-cc52-5374-b512-1f0aae4f653d
-- title:
--   Pf: pf tele
-- statement:
--   The Pf construction uses the pf tele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairFacts.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairFacts.lean#L11-L19

import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
import Definitions.hex_fe.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_UpperCountOfTopRows
import Definitions.hex_35.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairFacts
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
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.pf_tele (L K : ℕ → ℤ) (q : ℕ) (h : ∀ t, t < q → L (t + 1) ≤ K t) :
    ∑ t ∈ range (q + 1), (L t - K t) ≤ L 0 - K q := by sorry
