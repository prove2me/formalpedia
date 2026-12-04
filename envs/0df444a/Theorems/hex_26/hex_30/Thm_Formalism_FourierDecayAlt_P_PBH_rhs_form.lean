-- Prove2me | Theorems.hex_26.hex_30.Thm_Formalism_FourierDecayAlt_P_PBH_rhs_form
-- name    : Formalism.FourierDecayAlt.P.PBH.rhs_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:05:32.073562+00:00
-- url     : https://prove2.me/theorems/26304bde-767c-5a7b-9d6d-eb80e9a97a49
-- title:
--   PBH: rhs form
-- statement:
--   The PBH construction uses the rhs form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L131-L137

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Theorems.hex_dd.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx2_Split_rhs_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.rhs_form (q : Matrix (Fin (j + 1)) (Fin (j + 1)) ℂ) (X : U.RC k (j + 1) ρ) :
    U.muP k (j + 1) ρ q * U.Rn k (j + 1) ρ X =
      U.blk3 q (q * -(G.wMat (j + 1) * (Matrix.of X.1)ᴴ * Hpk k ρ))
        (q * (G.wMat (j + 1) * ((-(1 / 2 : ℂ)) • ((Matrix.of X.1)ᴴ * Hpk k ρ * Matrix.of X.1) + U.skewOf X.2)))
        0 1 (Matrix.of X.1) 0 0 (G.wMat (j + 1) * qᴴ⁻¹ * G.wMat (j + 1)) := by sorry
