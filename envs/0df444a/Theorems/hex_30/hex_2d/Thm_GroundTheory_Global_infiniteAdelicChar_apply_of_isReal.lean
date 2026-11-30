-- Prove2me | Theorems.hex_30.hex_2d.Thm_GroundTheory_Global_infiniteAdelicChar_apply_of_isReal
-- name    : GroundTheory.Global.infiniteAdelicChar_apply_of_isReal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:13.269513+00:00
-- url     : https://prove2.me/theorems/302de968-4be1-54ef-95c8-8ec51c8dc2cd
-- title:
--   Global: infinite Adelic Char apply of is Real
-- statement:
--   The Global construction uses the infinite Adelic Char apply of is Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L152-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L152-L155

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

theorem GroundTheory.Global.infiniteAdelicChar_apply_of_isReal {w : InfinitePlace K} (hw : IsReal w)
    (z : w.Completion) : infiniteAdelicChar K w z = 𝐞 (-extensionEmbeddingOfIsReal hw z) := by sorry
