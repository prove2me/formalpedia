-- Prove2me | Theorems.hex_1a.hex_65.Thm_GroundTheory_Global_finitePlaceIncl_apply
-- name    : GroundTheory.Global.finitePlaceIncl_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:52:38.834349+00:00
-- url     : https://prove2.me/theorems/1a652932-f4e4-4661-a4af-a6fdb8b9a563
-- title:
--   Global: finite Place Incl apply
-- statement:
--   The Global construction uses the finite Place Incl apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L74-L75

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.finitePlaceIncl_apply (v : HeightOneSpectrum (𝓞 K)) (x : v.adicCompletion K) :
    finitePlaceIncl v x = finiteAdeleInr (finiteAdeleSingleAdd v x) := by sorry
