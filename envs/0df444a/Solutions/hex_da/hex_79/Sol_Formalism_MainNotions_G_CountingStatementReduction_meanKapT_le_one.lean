-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.meanKapT_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:28:29.214646+00:00
-- url     : https://prove2.me/submissions/00df60e9-dba9-4cde-b97e-4483c5484ce4

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_11.hex_ea.Thm_Formalism_MainNotions_G_CountingStatementReduction_badShare_le_one
import Theorems.hex_eb.hex_3b.Thm_Formalism_MainNotions_G_CountingStatementReduction_meanBox_mono
import Theorems.hex_b9.hex_bf.Thm_Formalism_MainNotions_G_CountingStatementReduction_meanBox_one_le
import Theorems.hex_ee.hex_83.Thm_Formalism_MainNotions_G_CountingStatementReduction_meanKapT_eq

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

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst) (D : ℝ) : meanKapT C0 CE1 CE2 X D ≤ 1 := by
  rw [meanKapT_eq]
  exact (meanBox_mono X _ _ fun _ _ _ _ => badShare_le_one).trans (meanBox_one_le X)
end Formalism.MainNotions.G.CountingStatementReduction
