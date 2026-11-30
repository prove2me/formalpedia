-- Prove2me | Theorems.hex_41.hex_e6.Thm_Formalism_FourierDecayAlt_P_local_unit_heads
-- name    : Formalism.FourierDecayAlt.P.local_unit_heads
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T11:33:27.15681+00:00
-- url     : https://prove2.me/theorems/41e6959a-be2b-58a8-945d-4d7a1a073c64
-- title:
--   P: local unit heads
-- statement:
--   The P construction uses the local unit heads property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AxiomsFromFamilies.lean#L216-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AxiomsFromFamilies.lean#L216-L240

import Definitions.hex_c7.hex_19.Def_Formalism_HermitianCurvature_StatementJ
import Definitions.hex_99.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AxiomsFromFamilies
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField Formalism.FourierDecayAlt Formalism.FourierDecayAlt.J
open scoped ComplexConjugate ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Classical

theorem Formalism.FourierDecayAlt.P.local_unit_heads : LocalUnitHeads := by sorry
