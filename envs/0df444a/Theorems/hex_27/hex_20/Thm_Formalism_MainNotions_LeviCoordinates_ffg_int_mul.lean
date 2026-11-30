-- Prove2me | Theorems.hex_27.hex_20.Thm_Formalism_MainNotions_LeviCoordinates_ffg_int_mul
-- name    : Formalism.MainNotions.LeviCoordinates.ffg_int_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:08:28.936053+00:00
-- url     : https://prove2.me/theorems/2720dc9a-9aae-57b5-9994-d64e1cc1c817
-- title:
--   Levi Coordinates: ffg int mul
-- statement:
--   The Levi Coordinates construction uses the ffg int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean#L69-L74

import Definitions.hex_be.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfHasInfChar
import Definitions.hex_fc.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfgZeroOfInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {n : ℕ} {ε : Fin n → Bool}

theorem Formalism.MainNotions.LeviCoordinates.ffg_int_mul {u v : Formalism.REAL.UJ ε → ℂ} (hu : MemLp u 2 (Formalism.REAL.muG ε)) (hv : MemLp v 2 (Formalism.REAL.muG ε)) :
    Integrable (fun g => u g * star (v g)) (Formalism.REAL.muG ε) := by sorry
