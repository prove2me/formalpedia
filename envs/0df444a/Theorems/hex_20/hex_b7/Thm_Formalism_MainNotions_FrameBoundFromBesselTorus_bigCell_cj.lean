-- Prove2me | Theorems.hex_20.hex_b7.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_bigCell_cj
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.bigCell_cj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:12:39.227748+00:00
-- url     : https://prove2.me/theorems/20b77998-3093-4cb9-9db9-f5ec29ba7bf1
-- title:
--   Frame Bound From Bessel Torus: big Cell cj
-- statement:
--   The Frame Bound From Bessel Torus construction uses the big Cell cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L46-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/StarVecMulDM.lean#L46-L78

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.bigCell_cj (hκ : 0 < κ) (hτ : 0 < τ) (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    cj k r κ τ (bigCell k r c μ) = bigCell k r (fun a => ((tF r κ τ a.val ^ 2 : ℝ) : ℂ) * c a) μ := by sorry
