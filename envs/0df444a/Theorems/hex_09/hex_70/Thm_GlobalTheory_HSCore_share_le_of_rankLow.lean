-- Prove2me | Theorems.hex_09.hex_70.Thm_GlobalTheory_HSCore_share_le_of_rankLow
-- name    : GlobalTheory.HSCore.share_le_of_rankLow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:07:15.429919+00:00
-- url     : https://prove2.me/theorems/0970a25a-c504-5b43-9eee-1446125b4f91
-- title:
--   HSCore: share le of rank Low
-- statement:
--   The HSCore construction uses the share le of rank Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelRankDegreeShareLe.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithHilbertSamuelRankDegreeShareLe.lean#L15-L19

import Mathlib
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_b8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalSectionRankLowerBoundOfHilbertSamuelStatement
import Definitions.hex_a4.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithHilbertSamuelRankDegreeShareLe
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory GlobalTheory.HSCore

theorem GlobalTheory.HSCore.share_le_of_rankLow (h : RankLow) (F : Type) [Field F] [NumberField F] (X : Data F)
    (hn : IsNef F X.LA) (hb : IsBig F X.LA) : (X.R : ℤ) * X.del ≤ X.d := by sorry
