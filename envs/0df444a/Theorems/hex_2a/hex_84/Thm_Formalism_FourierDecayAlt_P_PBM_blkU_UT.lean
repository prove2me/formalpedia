-- Prove2me | Theorems.hex_2a.hex_84.Thm_Formalism_FourierDecayAlt_P_PBM_blkU_UT
-- name    : Formalism.FourierDecayAlt.P.PBM.blkU_UT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:58:04.414754+00:00
-- url     : https://prove2.me/theorems/2a841d75-1d8a-5ab0-90cc-59010cad40ef
-- title:
--   PBM: blk U UT
-- statement:
--   The PBM construction uses the blk U UT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LowerCoordinateProd.lean#L119-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LowerCoordinateProd.lean#L119-L119

import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_02.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankZeroApply
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Definitions.hex_79.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerCoordinateProd
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {r : ℕ} (w : Equiv.Perm (Fin (r + 1))) (w0 : Equiv.Perm (Fin r))
variable (hw : ∀ a : Fin r, w.symm a.castSucc = (w0.symm a).castSucc)
include hw
omit hw

theorem Formalism.FourierDecayAlt.P.PBM.blkU_UT {A : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ} (hA : A ∈ C2.UTset (r + 1)) : blkU A ∈ C2.UTset r := by sorry
