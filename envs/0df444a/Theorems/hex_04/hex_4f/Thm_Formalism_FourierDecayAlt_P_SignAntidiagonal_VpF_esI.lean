-- Prove2me | Theorems.hex_04.hex_4f.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_VpF_esI
-- name    : Formalism.FourierDecayAlt.P.SignAntidiagonal.VpF_esI
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:29:54.580716+00:00
-- url     : https://prove2.me/theorems/044fab51-2b8f-4747-bb92-3959d5518572
-- title:
--   Sign Antidiagonal: Vp F es I
-- statement:
--   The Sign Antidiagonal construction uses the Vp F es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPerturbedVectorOrthogonal.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianPerturbedVectorOrthogonal.lean#L68-L75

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

theorem Formalism.FourierDecayAlt.P.SignAntidiagonal.VpF_esI (hν : inWb k (m + 1) ν) (c : Fin (m + 1)) (hc : c ≠ i) :
    herm (Hpk k (m + 1)) (VpF m i ν) (bvec (esI k (m + 1) c)) = 0 := by sorry
