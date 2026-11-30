-- Prove2me | Theorems.hex_08.hex_1c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_rootCoords_cjT
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.rootCoords_cjT
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:29:51.521125+00:00
-- url     : https://prove2.me/theorems/081c10bc-270d-58a7-bed8-9eed91d23d9a
-- title:
--   Frame Bound From Bessel Torus: root Coords cj T
-- statement:
--   The Frame Bound From Bessel Torus construction uses the root Coords cj T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L89-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L89-L100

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.rootCoords_cjT (hκ : 0 < κ) (hτ : 0 < τ) {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z)
    (γ : Point ℂ (r + 1)) (x : Mt k r) (p : rootPat γ) :
    rootCoords k r ((τ : ℂ) • z) γ (cjT k r κ τ x) p =
      ((tF r κ τ p.1.2.val / tF r κ τ p.1.1.val : ℝ) : ℂ) * rootCoords k r z γ x p := by sorry
