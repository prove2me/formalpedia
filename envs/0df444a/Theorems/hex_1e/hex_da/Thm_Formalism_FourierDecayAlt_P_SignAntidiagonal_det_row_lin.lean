-- Prove2me | Theorems.hex_1e.hex_da.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_det_row_lin
-- name    : Formalism.FourierDecayAlt.P.SignAntidiagonal.det_row_lin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T19:14:17.609869+00:00
-- url     : https://prove2.me/theorems/1eda5544-fae8-4a09-b80f-39ed920fa2d8
-- title:
--   Sign Antidiagonal: det row lin
-- statement:
--   The Sign Antidiagonal construction uses the det row lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StrictMonoSnoc.lean#L21-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/StrictMonoSnoc.lean#L21-L42

import Definitions.hex_c2.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondExpansionIdentity
import Definitions.hex_d3.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictMonoSnoc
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
open Formalism.FourierDecayAlt.C3 Formalism.REAL Formalism.QuantumDeterminants

theorem Formalism.FourierDecayAlt.P.SignAntidiagonal.det_row_lin {n : ℕ} {ι : Type} [Fintype ι] (X : Fin n → Fin n → ℂ) (i : Fin n) (η : ι → ℂ)
    (v : ι → Fin n → ℂ) (hrow : ∀ l, X i l = ∑ w, η w * v w l) :
    (Matrix.of X).det = ∑ w, η w * (Matrix.of fun a l => if a = i then v w l else X a l).det := by sorry
