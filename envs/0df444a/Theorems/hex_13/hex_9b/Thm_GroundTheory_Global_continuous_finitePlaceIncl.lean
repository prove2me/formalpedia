-- Prove2me | Theorems.hex_13.hex_9b.Thm_GroundTheory_Global_continuous_finitePlaceIncl
-- name    : GroundTheory.Global.continuous_finitePlaceIncl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:44:54.166493+00:00
-- url     : https://prove2.me/theorems/139bfd36-f1c0-5a16-89b6-3160ed02139c
-- title:
--   Global: continuous finite Place Incl
-- statement:
--   The Global construction uses the continuous finite Place Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L77-L79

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

theorem GroundTheory.Global.continuous_finitePlaceIncl (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (finitePlaceIncl (K := K) v) := by sorry
