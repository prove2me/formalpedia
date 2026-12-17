-- Prove2me | Theorems.hex_2d.hex_57.Thm_GlobalTheory_HSNef_log_add_log_le_of_mul_le_mul
-- name    : GlobalTheory.HSNef.log_add_log_le_of_mul_le_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:23:42.229494+00:00
-- url     : https://prove2.me/theorems/2d57aacd-6582-5fc8-8b43-c67674d047a4
-- title:
--   HSNef: log add log le of mul le mul
-- statement:
--   The HSNef construction uses the log add log le of mul le mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallSectionCountLogTwistContinuityAbove.lean#L18-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallSectionCountLogTwistContinuityAbove.lean#L18-L32

import Mathlib
import Definitions.hex_2f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmallFam
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_94.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogNcardSeminormBallExpSmallLeStatement
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSeminormBallFamilySectionBallsStatement
import Definitions.hex_b9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCountNearbyPowersSecondBundleLeStatement
import Definitions.hex_b3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermLineBundlePairSectionBallFiniteStatement
import Definitions.hex_1a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EncardSmallSectionsMulLeQuotientPowerTwistStatement
import Definitions.hex_4a.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSectionBallOfMulSmallSectionPowTwistStatement
import Definitions.hex_4b.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCountTwistExpRadiusLePowSuccStatement
import Definitions.hex_d3.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallSectionCountLogTwistContinuityAbove
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSNef
open GlobalTheory GlobalTheory.HSNef

theorem GlobalTheory.HSNef.log_add_log_le_of_mul_le_mul (a b c d e : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a * b ≤ c * d) (hce : c ≤ e) :
    Real.log a + Real.log b ≤ Real.log e + Real.log d := by sorry
