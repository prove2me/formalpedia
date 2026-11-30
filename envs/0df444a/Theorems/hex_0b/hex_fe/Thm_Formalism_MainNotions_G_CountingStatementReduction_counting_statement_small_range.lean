-- Prove2me | Theorems.hex_0b.hex_fe.Thm_Formalism_MainNotions_G_CountingStatementReduction_counting_statement_small_range
-- name    : Formalism.MainNotions.G.CountingStatementReduction.counting_statement_small_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:31:43.085804+00:00
-- url     : https://prove2.me/theorems/0bfed8e5-f555-5056-abaf-3fcfbad2293b
-- title:
--   Counting Statement Reduction: counting statement small range
-- statement:
--   The Counting Statement Reduction construction uses the counting statement small range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2423-L2429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2423-L2429

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.counting_statement_small_range (D : Formalism.BasicNotions.D7) (C0 CYb Cde Ck CD Cb CE1 CE2 Cc C : ℝ) (X : flipOneThree.Inst)
    (hY : X.L.Y ≤ C * (((X.S C0 CE1 CE2).t : ℝ) + 1) * X.N₁) : Conclusion1 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X := by sorry
