-- Prove2me | Theorems.hex_21.hex_36.Thm_Formalism_FourierDecayAlt_P_PBI_inWb_last
-- name    : Formalism.FourierDecayAlt.P.PBI.inWb_last
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:57:11.924414+00:00
-- url     : https://prove2.me/theorems/21360ae0-e4ff-59b8-afdf-20d7f7efc25d
-- title:
--   PBI: in Wb last
-- statement:
--   The PBI construction uses the in Wb last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormAnisotropicPart.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HermitianFormAnisotropicPart.lean#L41-L42

import Definitions.hex_35.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadCorrespondenceOfParts
import Definitions.hex_4a.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormAnisotropicPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBI.inWb_last {r : ℕ} (v : Fin (2 * (r - r) + k + 1) → ℂ) : inWb k (r - r) v := by sorry
