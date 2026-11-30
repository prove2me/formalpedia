-- Prove2me | Theorems.hex_29.hex_17.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_Hpk_mul_dMi
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.Hpk_mul_dMi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:31:04.141854+00:00
-- url     : https://prove2.me/theorems/29175a43-b823-5e7a-9778-bca9b8f13877
-- title:
--   Frame Bound From Bessel Torus: Hpk mul d Mi
-- statement:
--   The Frame Bound From Bessel Torus construction uses the Hpk mul d Mi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L20-L27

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.Hpk_mul_dMi (hκ : 0 < κ) (hτ : 0 < τ) : Hpk k r * dMi k r κ τ = dM k r κ τ * Hpk k r := by sorry
