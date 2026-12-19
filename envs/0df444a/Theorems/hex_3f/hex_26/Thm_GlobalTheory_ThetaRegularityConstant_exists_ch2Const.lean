-- Prove2me | Theorems.hex_3f.hex_26.Thm_GlobalTheory_ThetaRegularityConstant_exists_ch2Const
-- name    : GlobalTheory.ThetaRegularityConstant.exists_ch2Const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:29.600027+00:00
-- url     : https://prove2.me/theorems/3f26e4cd-dec7-5a3a-8535-a61c57e27844
-- title:
--   Theta Regularity Constant: exists ch2 Const
-- statement:
--   The Theta Regularity Constant construction uses the exists ch2 Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Ch2ConstantExists.lean#L65-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Ch2ConstantExists.lean#L65-L78

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_85.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaChernClassBoundStatement
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaChernClassBaseChangeStatement
import Definitions.hex_61.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeRegularCoverPullbackStatement
import Definitions.hex_24.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularCoverDegreeOmegaStatement
import Definitions.hex_67.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Ch2ConstantExists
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
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory GlobalTheory.ThetaRegularityConstant

theorem GlobalTheory.ThetaRegularityConstant.exists_ch2Const : GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.RegularAlteration → GlobalTheory.Published.ArithRiemannRoch →
    ∃ r, GlobalTheory.CovTest.Ch2Const r := by sorry
