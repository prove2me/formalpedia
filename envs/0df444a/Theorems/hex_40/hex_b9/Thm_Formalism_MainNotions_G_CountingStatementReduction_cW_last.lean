-- Prove2me | Theorems.hex_40.hex_b9.Thm_Formalism_MainNotions_G_CountingStatementReduction_cW_last
-- name    : Formalism.MainNotions.G.CountingStatementReduction.cW_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:31:08.979782+00:00
-- url     : https://prove2.me/theorems/40b9eaf2-0a5a-5f47-b0de-c5f07aa9bfca
-- title:
--   Counting Statement Reduction: c W last
-- statement:
--   The Counting Statement Reduction construction uses the c W last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L672-L676
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L672-L676

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.cW_last (O : Type) [CommRing O] [IsDomain O] (r : ℕ) :
    cW O (r + 1) (Fin.last r) = ((gam O (r + 1))⁻¹ : (CA O (r + 1))ˣ) *
      algebraMap (GLCoord O (r + 1 + 1)) (CA O (r + 1)) (g0r O (r + 1)) := by sorry
