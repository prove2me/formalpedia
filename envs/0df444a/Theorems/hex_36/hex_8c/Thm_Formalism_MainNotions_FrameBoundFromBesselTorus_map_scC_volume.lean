-- Prove2me | Theorems.hex_36.hex_8c.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_map_scC_volume
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.map_scC_volume
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:09:25.553066+00:00
-- url     : https://prove2.me/theorems/368c6567-ee17-5952-b279-72328b377d84
-- title:
--   Frame Bound From Bessel Torus: map sc C volume
-- statement:
--   The Frame Bound From Bessel Torus construction uses the map sc C volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L108-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousRootCoords.lean#L108-L116

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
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
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.map_scC_volume {P : Type*} [Fintype P] (lam : P → ℝ) (h : ∀ p, lam p ≠ 0) :
    (volume : Measure (P → ℂ)).map (fun v p => ((lam p : ℝ) : ℂ) * v p) =
      ENNReal.ofReal (∏ p, lam p ^ 2)⁻¹ • volume := by sorry
