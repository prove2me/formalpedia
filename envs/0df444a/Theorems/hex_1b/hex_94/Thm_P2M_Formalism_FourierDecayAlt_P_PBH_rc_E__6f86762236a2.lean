-- Prove2me | Theorems.hex_1b.hex_94.Thm_P2M_Formalism_FourierDecayAlt_P_PBH_rc_E__6f86762236a2
-- name    : P2M_Formalism_FourierDecayAlt_P_PBH_rc_E__6f86762236a2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:13:34.000331+00:00
-- url     : https://prove2.me/theorems/1b94338e-ee3c-5475-bc84-3c2d2fcc1dda
-- title:
--   P2 M Formalism Fourier Decay Alt P PBH rc E  6f86762236a2: P2 M Formalism Fourier Decay Alt P PBH rc E  6f86762236a2
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBH rc E  6f86762236a2 construction uses the P2 M Formalism Fourier Decay Alt P PBH rc E  6f86762236a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L354-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L354-L357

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
open Dx2.Split

theorem P2M_Formalism_FourierDecayAlt_P_PBH_rc_E__6f86762236a2 (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) (b : Fin j) :
    (U.Rn k 1 ρ y * Matrix.of x.1) (U.eB k 1 ρ (Sum.inr 0)) b = cb x b := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBH».«rc_E'» := P2M_Formalism_FourierDecayAlt_P_PBH_rc_E__6f86762236a2
