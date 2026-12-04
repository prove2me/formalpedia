-- Prove2me | Theorems.hex_22.hex_96.Thm_GroundTheory_Global_HeckeCharacter_discrNormConductor_one
-- name    : GroundTheory.Global.HeckeCharacter.discrNormConductor_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:30:02.079637+00:00
-- url     : https://prove2.me/theorems/22966e97-2786-5974-ba1e-63ef3a96e9c3
-- title:
--   Hecke Character: discr Norm Conductor one
-- statement:
--   The Hecke Character construction uses the discr Norm Conductor one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/DedekindContinuation.lean#L21-L23

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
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
open scoped NumberField.AdeleRing Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter

theorem GroundTheory.Global.HeckeCharacter.discrNormConductor_one : (1 : HeckeCharacter K).discrNormConductor = |(discr K : ℝ)| := by sorry
