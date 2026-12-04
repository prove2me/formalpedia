-- Prove2me | Theorems.hex_43.hex_bc.Thm_Formalism_FourierDecayAlt_P_PBH_ell_RX
-- name    : Formalism.FourierDecayAlt.P.PBH.ell_RX
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:05:12.239155+00:00
-- url     : https://prove2.me/theorems/43bc5b8e-019d-5670-853b-f6db5fb3c6b7
-- title:
--   PBH: ell RX
-- statement:
--   The PBH construction uses the ell RX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L195-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L195-L210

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

theorem Formalism.FourierDecayAlt.P.PBH.ell_RX (x : U.RC k j (1 + ρ)) (y : U.RC k 1 ρ) (z : Fin (2 * (j + 1 + ρ) + k + 1) → ℂ)
    (hz : inWb k (j + 1 + ρ) z) :
    ell k (j + 1 + ρ) z (U.Rn k (j + 1) ρ (XC x y)) =
      if hρ : 0 < ρ then -Matrix.vecMul (star (cy y)) (Hpk k ρ) ⟨0, by omega⟩
      else -(Matrix.vecMul (star (cy y)) (Hpk k ρ) ⬝ᵥ U.lowV k (j + 1) ρ z) := by sorry
