-- Prove2me | Theorems.hex_28.hex_5e.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_hermitian_perturbed_vector_orthogonal
-- name    : Formalism.FourierDecayAlt.P.SignAntidiagonal.hermitian_perturbed_vector_orthogonal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:06:16.409309+00:00
-- url     : https://prove2.me/theorems/285e2cd2-1366-55ca-b040-548bfab7d275
-- title:
--   Sign Antidiagonal: hermitian perturbed vector orthogonal
-- statement:
--   The Sign Antidiagonal construction uses the hermitian perturbed vector orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPerturbedVectorOrthogonal.lean#L77-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPerturbedVectorOrthogonal.lean#L77-L88

import Definitions.hex_35.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInsertionVectorOrthogonal
import Definitions.hex_33.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianPerturbedVectorOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SignAntidiagonal
open Formalism.FourierDecayAlt.C3 Formalism.QuantumDeterminants
noncomputable section
variable {k : ℕ} (m : ℕ) (i : Fin (m + 1)) (ν : Fin (2 * (m + 1) + k + 1) → ℂ)

theorem Formalism.FourierDecayAlt.P.SignAntidiagonal.hermitian_perturbed_vector_orthogonal (z' : Fin (2 * (m + 1) + k + 1) → ℂ) (hz : inWb k (m + 1) z') (hν : inWb k (m + 1) ν)
    (hzν : herm (Hpk k (m + 1)) z' ν = 0) : herm (Hpk k (m + 1)) z' (VpF m i ν) = 0 := by sorry
