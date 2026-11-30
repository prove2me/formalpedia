-- Prove2me | Theorems.hex_01.hex_dd.Thm_Formalism_FourierDecayAlt_P_Ux2_symmetricScalarBlockMatrix_transpose
-- name    : Formalism.FourierDecayAlt.P.Ux2.symmetricScalarBlockMatrix_transpose
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T16:25:43.946626+00:00
-- url     : https://prove2.me/theorems/01ddfc5a-c331-4d06-8bde-7253480186e8
-- title:
--   Ux2: symmetric Scalar Block Matrix transpose
-- statement:
--   The Ux2 construction uses the symmetric Scalar Block Matrix transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixTranspose.lean#L679-L683
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymmetricScalarBlockMatrixTranspose.lean#L679-L683

import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_68.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MulDiagOfTriangular
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Ux2
variable {p s : ℕ}

theorem Formalism.FourierDecayAlt.P.Ux2.symmetricScalarBlockMatrix_transpose (A : Matrix (Fin p) (Fin p) ℂ) (B : Matrix (Fin p) (Fin s) ℂ)
    (C : Matrix (Fin s) (Fin p) ℂ) (D : Matrix (Fin s) (Fin s) ℂ) :
    (blk2 A B C D)ᵀ = blk2 Aᵀ Cᵀ Bᵀ Dᵀ := by sorry
