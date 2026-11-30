-- Prove2me | Theorems.hex_1b.hex_19.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_scEI_mem
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.scEI_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:06.684266+00:00
-- url     : https://prove2.me/theorems/1b194e1a-476c-54b1-b0ea-f21f869267d3
-- title:
--   Frame Bound From Bessel Torus: sc EI mem
-- statement:
--   The Frame Bound From Bessel Torus construction uses the sc EI mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L189-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/SpanMemOfImage.lean#L189-L195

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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.scEI_mem (hκ : 0 < κ) (hτ : 0 < τ) :
    ∀ x ∈ lieE (Nset k r), scEI k r κ τ x ∈ lieE (Nset k r) := by sorry
