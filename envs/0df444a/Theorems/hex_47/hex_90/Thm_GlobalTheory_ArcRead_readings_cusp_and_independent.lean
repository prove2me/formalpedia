-- Prove2me | Theorems.hex_47.hex_90.Thm_GlobalTheory_ArcRead_readings_cusp_and_independent
-- name    : GlobalTheory.ArcRead.readings_cusp_and_independent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:57:13.297205+00:00
-- url     : https://prove2.me/theorems/4790b7df-cb99-5c22-8e1c-d79026833972
-- title:
--   Arc Read: readings cusp and independent
-- statement:
--   The Arc Read construction uses the readings cusp and independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ReadingsCuspAndIndependent.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ReadingsCuspAndIndependent.lean#L15-L22

import Mathlib
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpA
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormFrameReadingsLinearIndependent
import Definitions.hex_0a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ReadingsCuspAndIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions GlobalTheory.ArcCM GlobalTheory.Shares
open GlobalTheory GlobalTheory.ArcRead
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.ArcRead.readings_cusp_and_independent :
    ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ), InR D j → TieReadSt h j := by sorry
