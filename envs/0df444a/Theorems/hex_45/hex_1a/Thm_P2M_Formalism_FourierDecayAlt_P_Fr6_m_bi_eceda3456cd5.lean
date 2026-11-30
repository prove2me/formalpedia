-- Prove2me | Theorems.hex_45.hex_1a.Thm_P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
-- name    : P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:32:58.00588+00:00
-- url     : https://prove2.me/theorems/451ac688-f27f-42d2-9ba4-764988af6c86
-- title:
--   P2 M Formalism Fourier Decay Alt P Fr6 m bi eceda3456cd5: P2 M Formalism Fourier Decay Alt P Fr6 m bi eceda3456cd5
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Fr6 m bi eceda3456cd5 construction uses the P2 M Formalism Fourier Decay Alt P Fr6 m bi eceda3456cd5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L329-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/EmbedLoweringConstant.lean#L329-L329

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

theorem P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5 (L : LevelData A r) : L.ζbi ∈ zfns L := by sorry

alias «Formalism».«FourierDecayAlt».«P».«Fr6».«mζbi» := P2M_Formalism_FourierDecayAlt_P_Fr6_m_bi_eceda3456cd5
