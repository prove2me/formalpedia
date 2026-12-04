-- Prove2me | Theorems.hex_39.hex_e2.Thm_GroundTheory_Global_differentiableAt_continuedDedekindZeta
-- name    : GroundTheory.Global.differentiableAt_continuedDedekindZeta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:30:13.055776+00:00
-- url     : https://prove2.me/theorems/39e25ff9-b89d-5998-b712-b7871bee7811
-- title:
--   Global: differentiable At continued Dedekind Zeta
-- statement:
--   The Global construction uses the differentiable At continued Dedekind Zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindZetaContinuation.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindZetaContinuation.lean#L64-L66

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

theorem GroundTheory.Global.differentiableAt_continuedDedekindZeta {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (continuedDedekindZeta K) s := by sorry
