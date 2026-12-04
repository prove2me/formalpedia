-- Prove2me | Theorems.hex_09.hex_45.Thm_GroundTheory_Global_discr_cpow_mul_gamma_inv_zero
-- name    : GroundTheory.Global.discr_cpow_mul_gamma_inv_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:50.050273+00:00
-- url     : https://prove2.me/theorems/094556cd-af6e-5e8b-a849-83b5ae944067
-- title:
--   Global: discr cpow mul gamma inv zero
-- statement:
--   The Global construction uses the discr cpow mul gamma inv zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindZetaContinuation.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindZetaContinuation.lean#L15-L21

import Mathlib
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Definitions.hex_ca.hex_a0.Def_GroundTheory_GlobalFields_TateThesis_DedekindZetaContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped Real
open GroundTheory GroundTheory.Global
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
open HeckeCharacter

theorem GroundTheory.Global.discr_cpow_mul_gamma_inv_zero :
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-((0 : ℂ) / 2)) *
      (Gammaℝ 0 ^ nrRealPlaces K * Gammaℂ 0 ^ nrComplexPlaces K)⁻¹ = 0 := by sorry
