-- Prove2me | Theorems.hex_41.hex_09.Thm_GlobalTheory_T_adelicDatum_level_equivariance_first_coupled_step
-- name    : GlobalTheory.T.adelicDatum_level_equivariance_first_coupled_step
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T00:31:57.038207+00:00
-- url     : https://prove2.me/theorems/4109aea6-fc2b-5a87-80ca-c90c61c6eba1
-- title:
--   T: adelic Datum level equivariance first coupled step
-- statement:
--   The T construction uses the adelic Datum level equivariance first coupled step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicDatumLevelEquivarianceFirstCoupledStepStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicDatumLevelEquivarianceFirstCoupledStepStatement.lean#L6-L7

import Mathlib
import Definitions.hex_ae.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumLevelEquivarianceFirstCoupledStep
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_1d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumLevelEquivarianceFirstCoupledStepStatement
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

theorem GlobalTheory.T.adelicDatum_level_equivariance_first_coupled_step : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => PtEx A a → MuLaw t u μ dtU → ∀ i hi, i = t.m2 → PtAway A a i hi → LevAt A dtU a i hi) := by sorry
