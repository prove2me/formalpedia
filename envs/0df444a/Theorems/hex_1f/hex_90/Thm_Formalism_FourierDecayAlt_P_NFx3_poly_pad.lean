-- Prove2me | Theorems.hex_1f.hex_90.Thm_Formalism_FourierDecayAlt_P_NFx3_poly_pad
-- name    : Formalism.FourierDecayAlt.P.NFx3.poly_pad
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:35:32.422597+00:00
-- url     : https://prove2.me/theorems/1f90925a-1378-56e2-a9cf-11a4ee8680e5
-- title:
--   NFx3: poly pad
-- statement:
--   The NFx3 construction uses the poly pad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/InterpolationInverseMatrixSumIdentity.lean#L13-L27

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt.P

theorem Formalism.FourierDecayAlt.P.NFx3.poly_pad {A : Type} [Ring A] [Algebra ℂ A] (m n : ℕ) (hmn : m < n) (t : A) (a : ℕ → A) (Y : ℂ) :
    ∑ j ∈ range n, Y ^ j • (if j < m then a j else if j = m then t else 0) = Y ^ m • t + ∑ j ∈ range m, Y ^ j • a j := by sorry
