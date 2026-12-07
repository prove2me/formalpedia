-- Prove2me | Theorems.hex_21.hex_77.Thm_GlobalTheory_CM_ActRight_bar_bar
-- name    : GlobalTheory.CM.ActRight.bar_bar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:11:20.748758+00:00
-- url     : https://prove2.me/theorems/21770306-962f-5709-bb27-9da859021a9f
-- title:
--   Act Right: bar bar
-- statement:
--   The Act Right construction uses the bar bar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingSmulRightConj.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilPairingSmulRightConj.lean#L14-L18

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_0a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingSmulRightConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.ActRight
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CM.ActRight.bar_bar (H : Host E) (s : 𝓞 E) : H.bar (H.bar s) = s := by sorry
