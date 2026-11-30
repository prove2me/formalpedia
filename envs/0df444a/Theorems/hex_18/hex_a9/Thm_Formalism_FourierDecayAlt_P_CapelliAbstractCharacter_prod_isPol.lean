-- Prove2me | Theorems.hex_18.hex_a9.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_prod_isPol
-- name    : Formalism.FourierDecayAlt.P.CapelliAbstractCharacter.prod_isPol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T18:54:45.224303+00:00
-- url     : https://prove2.me/theorems/18a96abf-db5f-4843-957d-abbbe3f3d275
-- title:
--   Capelli Abstract Character: prod is Pol
-- statement:
--   The Capelli Abstract Character construction uses the prod is Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CapelliAbstractCharacter.lean#L63-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CapelliAbstractCharacter.lean#L63-L74

import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Definitions.hex_20.hex_04.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliAbstractCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CapelliAbstractCharacter
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr

theorem Formalism.FourierDecayAlt.P.CapelliAbstractCharacter.prod_isPol {A : Type} [Ring A] [Algebra ℂ A] (t : ℕ) (α β : Fin t → A) :
    IsPol (t + 1) (fun u : ℂ => (List.ofFn fun k : Fin t => u • α k + β k).prod) := by sorry
