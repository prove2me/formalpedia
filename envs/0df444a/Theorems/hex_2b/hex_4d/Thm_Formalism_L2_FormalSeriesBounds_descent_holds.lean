-- Prove2me | Theorems.hex_2b.hex_4d.Thm_Formalism_L2_FormalSeriesBounds_descent_holds
-- name    : Formalism.L2.FormalSeriesBounds.descent_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T04:03:25.694697+00:00
-- url     : https://prove2.me/theorems/2b4dd523-7cd1-551d-8a01-0443ef8436ac
-- title:
--   Formal Series Bounds: descent holds
-- statement:
--   The Formal Series Bounds construction uses the descent holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieMain.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieMain.lean#L53-L53

import Definitions.hex_58.hex_11.Def_Formalism_LocalToGlobal_CharacterGerms_NormOneIntegral
import Definitions.hex_f5.hex_c6.Def_Formalism_LocalToGlobal_CharacterGerms_FinTwoNeOneSub
import Definitions.hex_82.hex_c1.Def_Formalism_LocalToGlobal_CharacterGerms_NormOneRowInvariant
import Definitions.hex_1c.hex_63.Def_Formalism_LocalToGlobal_CharacterGerms_NormOneRowDegrees
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_0a.hex_64.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePHStab
import Definitions.hex_21.hex_d3.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSingleSubstOfLowDegree
import Definitions.hex_0b.hex_0b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEq2
import Definitions.hex_9f.hex_ba.Def_Formalism_LocalToGlobal_CharacterGerms_IndependenceBoundRaw
import Definitions.hex_87.hex_13.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieAxes
import Definitions.hex_6b.hex_1c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerate
import Definitions.hex_c9.hex_a3.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieCH
import Definitions.hex_ac.hex_2a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieChar
import Definitions.hex_c4.hex_68.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieLab
import Definitions.hex_62.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieDesc
import Definitions.hex_69.hex_b1.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePNabMapSt
import Definitions.hex_1c.hex_9d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePNvalEqSt
import Definitions.hex_ca.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePDescSpanFinal
import Definitions.hex_7a.hex_bd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValK
import Definitions.hex_a0.hex_b7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTDone
import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
import Definitions.hex_c3.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieP_TCoord
import Definitions.hex_90.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_CharacterHypothesisUnramified
import Definitions.hex_6c.hex_3b.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroMultiplicationEval
import Definitions.hex_9a.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSliceMultiplication
import Definitions.hex_24.hex_62.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfUnconditional
import Definitions.hex_fc.hex_a4.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds Formalism.L2.Pj NumberField Formalism.L2.FormalSeriesBounds.RF
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)]

theorem Formalism.L2.FormalSeriesBounds.descent_holds : DescentSt Xo c := by sorry
