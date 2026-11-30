-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.evalG_genA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:53:52.84851+00:00
-- url     : https://prove2.me/submissions/a1357482-a8e8-46c4-b725-a572d446efa1

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_af.hex_5b.Thm_Formalism_MainNotions_G_CountingStatementReduction_evalG_map
import Theorems.hex_1e.hex_c8.Thm_Formalism_MainNotions_G_CountingStatementReduction_genG_unit
import Theorems.hex_ef.hex_91.Thm_Formalism_MainNotions_G_CountingStatementReduction_evalG_genG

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
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable (O : Type) [CommRing O] [IsDomain O] (n : ℕ)
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (f : GLCoord O (n + 1)) : evalG (R := O) (genA O n) (genA_unit O n) f = iotaA O n f := by
  have h := evalG_map (iotaA O n) (genG O (n + 1)) (genG_unit O (n + 1)) (genA_unit O n) f
  rw [evalG_genG] at h
  exact h.symm
end Formalism.MainNotions.G.CountingStatementReduction
