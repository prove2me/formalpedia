-- Prove2me | Theorems.hex_41.hex_d6.Thm_Formalism_FourierDecayAlt_P_PBN_unit_matrix_zero_mul_apply
-- name    : Formalism.FourierDecayAlt.P.PBN.unit_matrix_zero_mul_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:57:06.948291+00:00
-- url     : https://prove2.me/theorems/41d63837-f766-5559-bc90-832addbad297
-- title:
--   PBN: unit matrix zero mul apply
-- statement:
--   The PBN construction uses the unit matrix zero mul apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellAction.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WeylCellAction.lean#L18-L26

import Definitions.hex_76.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopFirstOfParts
import Definitions.hex_2b.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniRightIntegral
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_5b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.PBF
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {n r : ℕ}

theorem Formalism.FourierDecayAlt.P.PBN.unit_matrix_zero_mul_apply (N : SlopeTestRemainingChoices (Fin (n + 1)) A) (i : Fin 2) (e : Ix (Fin n)) (m : Ix (Fin (n + 1))) :
    (eU (0 : Fin (n + 1)) i 0 * N : SlopeTestRemainingChoices (Fin (n + 1)) A) (Fin.cons 0 e) m =
      if (0 : Fin 2) = i then N (Fin.cons 0 e) m else 0 := by sorry
