-- Prove2me | Theorems.hex_40.hex_a9.Thm_Formalism_MainNotions_ColumnSystems_Pf_chainDim_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.chainDim_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:26:54.82407+00:00
-- url     : https://prove2.me/theorems/40a9506e-a3f6-4f12-84bd-a6afc7aea89a
-- title:
--   Pf: chain Dim of
-- statement:
--   The Pf construction uses the chain Dim of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ChainDim.lean#L52-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ChainDim.lean#L52-L57

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_35.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ChainDim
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

theorem Formalism.MainNotions.ColumnSystems.Pf.chainDim_of (hY : DimYAt) : ChainDimAt := by sorry
