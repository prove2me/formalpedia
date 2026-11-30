-- Prove2me | Theorems.hex_46.hex_62.Thm_Formalism_MainNotions_G_CountingStatementReduction_evaluation_generic_corner_entry
-- name    : Formalism.MainNotions.G.CountingStatementReduction.evaluation_generic_corner_entry
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:30:33.478212+00:00
-- url     : https://prove2.me/theorems/4662ea7b-044c-5dd7-bc7b-43c6bd092ceb
-- title:
--   Counting Statement Reduction: evaluation generic corner entry
-- statement:
--   The Counting Statement Reduction construction uses the evaluation generic corner entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L69-L74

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
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.evaluation_generic_corner_entry {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {r : ℕ}
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) A)
    (hg : IsUnit (aeval (fun x : Fin (r + 1) × Fin (r + 1) => g x.1 x.2) (genMat R (r + 1)).det)) :
    evalG (R := R) g hg (g0r R r) = g 0 (Fin.last r) := by sorry
