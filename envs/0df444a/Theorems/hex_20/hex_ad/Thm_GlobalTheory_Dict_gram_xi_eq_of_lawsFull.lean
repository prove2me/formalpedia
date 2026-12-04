-- Prove2me | Theorems.hex_20.hex_ad.Thm_GlobalTheory_Dict_gram_xi_eq_of_lawsFull
-- name    : GlobalTheory.Dict.gram_xi_eq_of_lawsFull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:43:30.175499+00:00
-- url     : https://prove2.me/theorems/20ad2539-8daf-5ebf-94ff-48a49cb20534
-- title:
--   Dict: gram xi eq of laws Full
-- statement:
--   The Dict construction uses the gram xi eq of laws Full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/GramXiEqOfLawsFull.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/GramXiEqOfLawsFull.lean#L16-L24

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_cf.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanInst
import Definitions.hex_29.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_JInjRdOf
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_0a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HolomorphicCuspFormsFramesLeSpanShortThetaReadinStatement
import Definitions.hex_7c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortThetaSeriesSpanCuspFormsWeightStatement
import Definitions.hex_6a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GramXiEqOfLawsFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra ReciprocityTheory.ChartRestriction.G.PullbackSections GlobalTheory.RunIn
open GlobalTheory GlobalTheory.Dict

theorem GlobalTheory.Dict.gram_xi_eq_of_lawsFull {D : D7} {T : Full D} (h : LawsFull T) :
    ∀ j, InR D j → ∀ k k', ((T.U j T.σ₀).X k).Gm = ((T.U j T.σ₀).X k').Gm ∧
      ((T.U j T.σ₀).X k).ξ0 = ((T.U j T.σ₀).X k').ξ0 := by sorry
