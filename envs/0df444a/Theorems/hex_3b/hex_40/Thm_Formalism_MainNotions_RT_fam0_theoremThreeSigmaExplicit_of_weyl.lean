-- Prove2me | Theorems.hex_3b.hex_40.Thm_Formalism_MainNotions_RT_fam0_theoremThreeSigmaExplicit_of_weyl
-- name    : Formalism.MainNotions.RT.fam0_theoremThreeSigmaExplicit_of_weyl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:20:24.985265+00:00
-- url     : https://prove2.me/theorems/3b401256-f8dc-5ad4-883f-c6c4d378b88d
-- title:
--   RT: fam0 theorem Three Sigma Explicit of weyl
-- statement:
--   The RT construction uses the fam0 theorem Three Sigma Explicit of weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeUnderScaleOfGeneral.lean#L162-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/TheoremThreeUnderScaleOfGeneral.lean#L162-L166

import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
import Definitions.hex_93.hex_39.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_NonvanishingBesselPeriod
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_9c.hex_47.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeUnderScaleOfGeneral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S MeasureTheory Matrix
variable {eps : ℝ}

theorem Formalism.MainNotions.RT.fam0_theoremThreeSigmaExplicit_of_weyl (Fm : FamP eps) (h3 : ∀ D, DiscreteSeriesDegreeBoundsOfScaleAgreement D) (hDs : ∀ D, DsigExT D) (hW : DiscreteSeriesWeylDimension.WeylForK)
    (hL : DiscreteSeriesWeylDimension.LowKMultOne) : flipTwoThree.fam0 Fm StandardLattice.SigmaDegreeTwoSidedBoundOfGap := by sorry
