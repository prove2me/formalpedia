-- Prove2me | Theorems.hex_1e.hex_c8.Thm_Formalism_MainNotions_G_CountingStatementReduction_genG_unit
-- name    : Formalism.MainNotions.G.CountingStatementReduction.genG_unit
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:33:39.214172+00:00
-- url     : https://prove2.me/theorems/1ec80fc0-0fd0-5f50-b0c0-0d8e8860247b
-- title:
--   Counting Statement Reduction: gen G unit
-- statement:
--   The Counting Statement Reduction construction uses the gen G unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L483-L484
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L483-L484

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

theorem Formalism.MainNotions.G.CountingStatementReduction.genG_unit : IsUnit (aeval (fun x : Fin n × Fin n => genG O n x.1 x.2) (genMat O n).det) := by sorry
