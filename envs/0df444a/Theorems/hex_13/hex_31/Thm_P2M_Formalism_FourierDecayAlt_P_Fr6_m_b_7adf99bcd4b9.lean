-- Prove2me | Theorems.hex_13.hex_31.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_b_7adf99bcd4b9
-- name    : P2M_Formalism_FourierDecayAlt_P_Fr6_m_b_7adf99bcd4b9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:33:39.61806+00:00
-- url     : https://prove2.me/theorems/1331e4f7-1167-4ab0-8434-8267377bf3b8
-- title:
--   P2 M Formalism Fourier Decay Alt P Fr6 m b 7adf99bcd4b9: P2 M Formalism Fourier Decay Alt P Fr6 m b 7adf99bcd4b9
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Fr6 m b 7adf99bcd4b9 construction uses the P2 M Formalism Fourier Decay Alt P Fr6 m b 7adf99bcd4b9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L328-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L328-L328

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

theorem P2M_Formalism_FourierDecayAlt_P_Fr6_m_b_7adf99bcd4b9 (L : LevelData A r) : L.ζb ∈ zfns L := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Fr6».«mζb» := P2M_Formalism_FourierDecayAlt_P_Fr6_m_b_7adf99bcd4b9
