-- Prove2me | Theorems.hex_38.hex_98.Thm_Formalism_MainNotions_Proposition5Numerics_sl_lt_real
-- name    : Formalism.MainNotions.Proposition5Numerics.sl_lt_real
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T09:28:30.402785+00:00
-- url     : https://prove2.me/theorems/38988dfc-1484-5aa2-a3e7-e8526f9230b4
-- title:
--   Proposition5 Numerics: sl lt real
-- statement:
--   The Proposition5 Numerics construction uses the sl lt real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TriangularCountLeSq.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/TriangularCountLeSq.lean#L45-L52

import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_e8.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TriangularCountLeSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData

theorem Formalism.MainNotions.Proposition5Numerics.sl_lt_real (B Y k : ℝ) (s : ℤ) (hs : s = ⌊B / (Y * k ^ 2)⌋) (hB : 0 < B) (hY : 2 ≤ Y) (hk : 1 ≤ k) :
    3 / 8 * (s : ℝ) < B / 2 := by sorry
