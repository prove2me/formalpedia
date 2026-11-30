-- Prove2me | Theorems.hex_06.hex_d7.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_Zhat_cj
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.Zhat_cj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:37:53.006946+00:00
-- url     : https://prove2.me/theorems/06d7380a-4661-4b29-81b5-ef5c9444b9d8
-- title:
--   Frame Bound From Bessel Torus: Zhat cj
-- statement:
--   The Frame Bound From Bessel Torus construction uses the Zhat cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L34-L44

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.Zhat_cj (hκ : 0 < κ) (hτ : 0 < τ) {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    (hz' : inWb k r z') (g : Mx k r) (a b : Fin (r + 1)) :
    Zhat k r ((τ : ℂ) • z) ((τ : ℂ) • z') (cj k r κ τ g) a b =
      ((tF r κ τ a.val * tF r κ τ b.val : ℝ) : ℂ) * Zhat k r z z' g a b := by sorry
