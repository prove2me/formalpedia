-- Prove2me | Theorems.hex_2c.hex_83.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_inWb_bvec_wI
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.inWb_bvec_wI
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:27:40.712457+00:00
-- url     : https://prove2.me/theorems/2c830450-a238-5974-a724-487a800b76ac
-- title:
--   Frame Bound From Bessel Torus: in Wb bvec w I
-- statement:
--   The Frame Bound From Bessel Torus construction uses the in Wb bvec w I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L109-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L109-L113

import Definitions.hex_be.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TrD
import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
set_option linter.unusedVariables false
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.inWb_bvec_wI (j : Fin (k + 1)) : inWb k r (bvec (wI k r j)) := by sorry
