-- Prove2me | Theorems.hex_04.hex_da.Thm_Formalism_FourierDecayAlt_P_Fr6_ins_affine
-- name    : Formalism.FourierDecayAlt.P.Fr6.ins_affine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T03:33:24.008221+00:00
-- url     : https://prove2.me/theorems/04daa74d-c55d-476e-a2ef-8a0fd4a6c0ab
-- title:
--   Fr6: ins affine
-- statement:
--   The Fr6 construction uses the ins affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L248-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L248-L257

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr6
set_option linter.unusedSimpArgs false
variable {A S : Type} [Ring A] [Algebra ℂ A] [Fintype S] [DecidableEq S]

theorem Formalism.FourierDecayAlt.P.Fr6.ins_affine (a : S) (p κ errorNonneg bivariateExponentMonomial E11 : SlopeTestRemainingChoices S A) (hκ : FreeOf a κ) :
    p + κ * ins a !![errorNonneg, bivariateExponentMonomial; 0, E11] = ins a !![p + κ * errorNonneg, κ * bivariateExponentMonomial; 0, p + κ * E11] := by sorry
