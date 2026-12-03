-- Prove2me | Theorems.hex_33.hex_c7.Thm_Formalism_FourierDecayAlt_P_PBH_hpk1
-- name    : Formalism.FourierDecayAlt.P.PBH.hpk1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:52:13.992152+00:00
-- url     : https://prove2.me/theorems/33c70ec3-cec3-52c5-9ad7-2ff4fd20431a
-- title:
--   PBH: hpk1
-- statement:
--   The PBH construction uses the hpk1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L87-L90

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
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

theorem Formalism.FourierDecayAlt.P.PBH.hpk1 (p q : U.Ix k 1 ρ) : Hpk k (1 + ρ) (U.eB k 1 ρ p) (U.eB k 1 ρ q) =
    Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (Hpk k ρ))
      (Matrix.fromRows (G.wMat 1) 0) (Matrix.fromCols (G.wMat 1) 0) 0 p q := by sorry
