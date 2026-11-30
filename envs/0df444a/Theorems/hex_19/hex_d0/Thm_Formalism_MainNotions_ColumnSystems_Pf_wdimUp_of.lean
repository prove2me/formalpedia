-- Prove2me | Theorems.hex_19.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_wdimUp_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wdimUp_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:17:15.738578+00:00
-- url     : https://prove2.me/theorems/19d00a8a-65f0-567d-9201-4f63d92de75d
-- title:
--   Pf: wdim Up of
-- statement:
--   The Pf construction uses the wdim Up of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WdimUp.lean#L183-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WdimUp.lean#L183-L193

import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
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
open Formalism.MainNotions.G Function

theorem Formalism.MainNotions.ColumnSystems.Pf.wdimUp_of (hCD : ChainDimAt) : WdimUpAt := by sorry
