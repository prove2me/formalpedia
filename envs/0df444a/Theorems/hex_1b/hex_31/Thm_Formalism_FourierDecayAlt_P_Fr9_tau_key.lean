-- Prove2me | Theorems.hex_1b.hex_31.Thm_Formalism_FourierDecayAlt_P_Fr9_tau_key
-- name    : Formalism.FourierDecayAlt.P.Fr9.tau_key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T13:04:20.593895+00:00
-- url     : https://prove2.me/theorems/1b316dff-78ce-4b24-ae64-403093356ae7
-- title:
--   Fr9: tau key
-- statement:
--   The Fr9 construction uses the tau key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteLevelZeroElement.lean#L233-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CommuteLevelZeroElement.lean#L233-L242

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_4d.hex_73.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagScalarCommuteTransposedRMatrix
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_9f.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteLevelZeroElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr9
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S]
  {r : ℕ}

theorem Formalism.FourierDecayAlt.P.Fr9.tau_key {B : Type*} [Ring B] [Algebra ℂ B] {τb τbi τ t12b t12 m : B} {d : ℂ} (h1 : τbi * τb = 1)
    (hc : Commute τb τ) (hm : t12b = τb * m)
    (hR : d • (t12b * τ - τ * t12b) = τb * t12 - τ * t12b) : d • (m * τ - τ * m) = t12 - τ * m := by sorry
