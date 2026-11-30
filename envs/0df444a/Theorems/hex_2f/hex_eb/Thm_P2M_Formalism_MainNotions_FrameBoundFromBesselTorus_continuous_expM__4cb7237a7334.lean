-- Prove2me | Theorems.hex_2f.hex_eb.Thm_P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_continuous_expM__4cb7237a7334
-- name    : P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_continuous_expM__4cb7237a7334
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:16:03.901924+00:00
-- url     : https://prove2.me/theorems/2feb624e-f12d-559e-a961-8d9fc6740abc
-- title:
--   P2 M Formalism Main Notions Frame Bound From Bessel Torus continuous exp M  4cb7237a7334: P2 M Formalism Main Notions Frame Bound From Bessel Torus continuous exp M  4cb7237a7334
-- statement:
--   The P2 M Formalism Main Notions Frame Bound From Bessel Torus continuous exp M  4cb7237a7334 construction uses the P2 M Formalism Main Notions Frame Bound From Bessel Torus continuous exp M  4cb7237a7334 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L236-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L236-L236

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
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
open scoped Matrix.Norms.Operator

theorem P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_continuous_expM__4cb7237a7334 : Continuous (fun X : Mx k r => NormedSpace.exp X) := by sorry

alias «Formalism».«MainNotions».«FrameBoundFromBesselTorus».«continuous_expM'» := P2M_Formalism_MainNotions_FrameBoundFromBesselTorus_continuous_expM__4cb7237a7334
