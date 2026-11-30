-- Prove2me | Theorems.hex_3a.hex_97.Thm_Formalism_REAL_compact_span_compact_stable
-- name    : Formalism.REAL.compact_span_compact_stable
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:44:55.852069+00:00
-- url     : https://prove2.me/theorems/3a97f7ec-289f-4ce5-a1b0-349c6bcf0153
-- title:
--   REAL: compact span compact stable
-- statement:
--   The REAL construction uses the compact span compact stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/NoncompactGeneratorRaisesPfil.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/NoncompactGeneratorRaisesPfil.lean#L19-L24

import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_b5.hex_34.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_NoncompactGeneratorRaisesPfil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Finset
noncomputable section
open Formalism Formalism.REAL
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ} (ε : Fin n → Bool)
    (E : Fin n → Fin n → Module.End ℂ V) (u : V)

theorem Formalism.REAL.compact_span_compact_stable : KStable ε E (kSpan ε E u) := by sorry
