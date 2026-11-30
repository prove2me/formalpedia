-- Prove2me | Theorems.hex_0b.hex_96.Thm_Formalism_MainNotions_ColumnSystems_Pf_countSmithAt_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.countSmithAt_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:04:59.232816+00:00
-- url     : https://prove2.me/theorems/0b96aea6-4c4a-5660-9537-f470aa13b5f5
-- title:
--   Pf: count Smith At of
-- statement:
--   The Pf construction uses the count Smith At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean#L182-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PartnersFactorsOfKernelSmith.lean#L182-L187

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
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
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Classical

theorem Formalism.MainNotions.ColumnSystems.Pf.countSmithAt_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc : ℝ}
    (h : KerSmithAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc) : CountSmithAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc := by sorry
