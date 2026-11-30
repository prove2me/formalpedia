-- Prove2me | Theorems.hex_1e.hex_4f.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_cj_mem_UH_iff
-- name    : Formalism.MainNotions.FrameBoundFromBesselTorus.cj_mem_UH_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:42:59.549397+00:00
-- url     : https://prove2.me/theorems/1e4f0199-0b45-5d1f-9f55-3cf0ad00430e
-- title:
--   Frame Bound From Bessel Torus: cj mem UH iff
-- statement:
--   The Frame Bound From Bessel Torus construction uses the cj mem UH iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousCjIT.lean#L161-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/ContinuousCjIT.lean#L161-L167

import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_9e.hex_8a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousCjIT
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

theorem Formalism.MainNotions.FrameBoundFromBesselTorus.cj_mem_UH_iff (hκ : 0 < κ) (hτ : 0 < τ) (g : Mx k r) :
    cj k r κ τ g ∈ UH (Hpk k r) ↔ g ∈ UH (Hpk k r) := by sorry
