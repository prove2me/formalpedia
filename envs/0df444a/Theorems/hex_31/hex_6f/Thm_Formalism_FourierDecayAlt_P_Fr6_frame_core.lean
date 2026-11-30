-- Prove2me | Theorems.hex_31.hex_6f.Thm_Formalism_FourierDecayAlt_P_Fr6_frame_core
-- name    : Formalism.FourierDecayAlt.P.Fr6.frame_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:33:15.520761+00:00
-- url     : https://prove2.me/theorems/316fac9c-5ec0-4d06-abed-7db8342ee435
-- title:
--   Fr6: frame core
-- statement:
--   The Fr6 construction uses the frame core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L349-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L349-L356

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
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}

theorem Formalism.FourierDecayAlt.P.Fr6.frame_core {L : LevelData A r} {f : FrameData S A} (hf : IsFrame L f) {Y Ya : ℂ} (hY : Y ∈ f.reg)
    (hYa : Ya ∈ f.inv) (hYa1 : Ya + 1 ∈ f.inv) :
    (Y - Ya) • (io L.GG * f.x Y * f.l L Ya * f.F - f.l L Ya * (io L.GG * f.x Y) * f.F) =
      io L.GG * f.x Y * f.l L Ya * f.F - f.F * f.TT Y 1 0 := by sorry
