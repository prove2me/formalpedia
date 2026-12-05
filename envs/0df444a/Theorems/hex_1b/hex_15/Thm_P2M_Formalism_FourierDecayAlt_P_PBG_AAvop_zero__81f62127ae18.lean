-- Prove2me | Theorems.hex_1b.hex_15.Thm_P2M_Formalism_FourierDecayAlt_P_PBG_AAvop_zero__81f62127ae18
-- name    : P2M_Formalism_FourierDecayAlt_P_PBG_AAvop_zero__81f62127ae18
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:24.429016+00:00
-- url     : https://prove2.me/theorems/1b15c354-207c-55da-9ea4-3ef4b632c90f
-- title:
--   P2 M Formalism Fourier Decay Alt P PBG AAvop zero  81f62127ae18: P2 M Formalism Fourier Decay Alt P PBG AAvop zero  81f62127ae18
-- statement:
--   The P2 M Formalism Fourier Decay Alt P PBG AAvop zero  81f62127ae18 construction uses the P2 M Formalism Fourier Decay Alt P PBG AAvop zero  81f62127ae18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VLetZeroNear.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/VLetZeroNear.lean#L55-L62

import Definitions.hex_24.hex_64.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstDerivativeAtNormalSet
import Definitions.hex_f3.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VLetZeroNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem P2M_Formalism_FourierDecayAlt_P_PBG_AAvop_zero__81f62127ae18 (m : ℕ) (hm : m ≤ r) (ell : ℂ) (g : Q.Mx k r) :
    C3.AAvop k r m hm ell (fun _ : Q.Mx k r => (0 : E)) g = 0 := by sorry

alias «Formalism».«FourierDecayAlt».«P».«PBG».«AAvop_zero'» := P2M_Formalism_FourierDecayAlt_P_PBG_AAvop_zero__81f62127ae18
