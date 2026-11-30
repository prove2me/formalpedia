-- Prove2me | Theorems.hex_2b.hex_56.Thm_Formalism_MainNotions_G_CountingStatementReduction_not_dvd_corner_variable
-- name    : Formalism.MainNotions.G.CountingStatementReduction.not_dvd_corner_variable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:35:02.868869+00:00
-- url     : https://prove2.me/theorems/2b56d2f5-afc1-59a7-94fb-3792564acbc1
-- title:
--   Counting Statement Reduction: not dvd corner variable
-- statement:
--   The Counting Statement Reduction construction uses the not dvd corner variable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L645-L650
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L645-L650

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
open MvPolynomial Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable (O : Type) [CommRing O] [IsDomain O] (n : ℕ)
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.not_dvd_corner_variable (q : MvPolynomial (Fin (n + 1) × Fin (n + 1)) O) (hq : ¬ IsUnit (evOne O (n + 1) q)) :
    ¬ q ∣ X (0, 0) := by sorry
