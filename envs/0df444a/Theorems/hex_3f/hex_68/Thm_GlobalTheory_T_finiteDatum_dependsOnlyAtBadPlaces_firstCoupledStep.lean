-- Prove2me | Theorems.hex_3f.hex_68.Thm_GlobalTheory_T_finiteDatum_dependsOnlyAtBadPlaces_firstCoupledStep
-- name    : GlobalTheory.T.finiteDatum_dependsOnlyAtBadPlaces_firstCoupledStep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:46:29.062931+00:00
-- url     : https://prove2.me/theorems/3f68e43c-06e5-5ba9-860b-9ea2d407de5e
-- title:
--   T: finite Datum depends Only At Bad Places first Coupled Step
-- statement:
--   The T construction uses the finite Datum depends Only At Bad Places first Coupled Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumDependsOnlyAtBadPlacesFirstCoupledSteStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumDependsOnlyAtBadPlacesFirstCoupledSteStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesFirstCoupledSte
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_76.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesFirstCoupledSteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteDatum_dependsOnlyAtBadPlaces_firstCoupledStep : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => ∀ i hi, i = t.m2 → PtAway A a i hi) := by sorry
