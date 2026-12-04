-- Prove2me | Theorems.hex_3d.hex_d9.Thm_Formalism_FourierDecayAlt_P_PBH_lowV_lowV
-- name    : Formalism.FourierDecayAlt.P.PBH.lowV_lowV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:05:49.681178+00:00
-- url     : https://prove2.me/theorems/3dd9871e-38c3-529d-ac08-300f3598b86c
-- title:
--   PBH: low V low V
-- statement:
--   The PBH construction uses the low V low V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L229-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L229-L236

import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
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
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split

theorem Formalism.FourierDecayAlt.P.PBH.lowV_lowV (z : Fin (2 * (j + 1 + ρ) + k + 1) → ℂ) :
    U.lowV k 1 ρ (U.lowV k j (1 + ρ) (D.castV (hsv k j ρ) z)) = U.lowV k (j + 1) ρ z := by sorry
