-- Prove2me | Theorems.hex_16.hex_1d.Thm_Formalism_FourierDecayAlt_P_DiagonalScalarMatrices_interp_any
-- name    : Formalism.FourierDecayAlt.P.DiagonalScalarMatrices.interp_any
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:41:32.768+00:00
-- url     : https://prove2.me/theorems/161dd1fc-ab97-5ebf-a7bd-9873c8a7cfae
-- title:
--   Diagonal Scalar Matrices: interp any
-- statement:
--   The Diagonal Scalar Matrices construction uses the interp any property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadWeightAtOfExists.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HeadWeightAtOfExists.lean#L13-L17

import Definitions.hex_63.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CastVMulVecLift
import Definitions.hex_2c.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetCornerMatrixLevelZero
import Definitions.hex_1e.hex_2f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadWeightAtOfExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DiagonalScalarMatrices
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF

theorem Formalism.FourierDecayAlt.P.DiagonalScalarMatrices.interp_any {ι : Type} [Fintype ι] (node : ι → ℂ) (hinj : Function.Injective node) (f : ι → ℂ) :
    ∃ q : Polynomial ℂ, ∀ i, q.eval (node i) = f i := by sorry
