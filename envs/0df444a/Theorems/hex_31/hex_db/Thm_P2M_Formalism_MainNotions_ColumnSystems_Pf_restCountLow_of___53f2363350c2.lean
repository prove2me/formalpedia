-- Prove2me | Theorems.hex_31.hex_db.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_restCountLow_of___53f2363350c2
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_restCountLow_of___53f2363350c2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:09:49.698161+00:00
-- url     : https://prove2.me/theorems/31dbfb64-e629-543a-bf5a-ab3427742bce
-- title:
--   P2 M Formalism Main Notions Column Systems Pf rest Count Low of   53f2363350c2: P2 M Formalism Main Notions Column Systems Pf rest Count Low of   53f2363350c2
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf rest Count Low of   53f2363350c2 construction uses the P2 M Formalism Main Notions Column Systems Pf rest Count Low of   53f2363350c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L720-L721
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L720-L721

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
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

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_restCountLow_of___53f2363350c2 (hCD : ChainDimAt) (hT : RestTail) (hMU : RestMatchUp) (hK : KeptBlocksBeyondThreshold) : RestCountLow := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«restCountLow_of''» := P2M_Formalism_MainNotions_ColumnSystems_Pf_restCountLow_of___53f2363350c2
