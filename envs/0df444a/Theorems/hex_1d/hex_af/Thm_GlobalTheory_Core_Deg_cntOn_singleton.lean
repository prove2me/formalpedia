-- Prove2me | Theorems.hex_1d.hex_af.Thm_GlobalTheory_Core_Deg_cntOn_singleton
-- name    : GlobalTheory.Core.Deg.cntOn_singleton
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:37:21.208257+00:00
-- url     : https://prove2.me/theorems/1daff893-d5a1-5cda-80c9-7ae323d23e3f
-- title:
--   Deg: cnt On singleton
-- statement:
--   The Deg construction uses the cnt On singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CntOnSingleton.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CntOnSingleton.lean#L22-L38

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_26.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeSizeZ
import Definitions.hex_54.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivIntegral
import Definitions.hex_2f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CntClLeEncardMul
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeProdReal
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanCountPrimitiveSublatticesOverGenus
import Definitions.hex_b2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeanPrimitiveCorankOneSublatticesBound
import Definitions.hex_59.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsRawMassAndGenusMass
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CntOnSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma GlobalTheory.Core.Deg
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Deg

theorem GlobalTheory.Core.Deg.cntOn_singleton : Formalism.HermitianLatticesTheory.SiegelMassRatio → ∀ c : ℝ, CntOn {c} := by sorry
