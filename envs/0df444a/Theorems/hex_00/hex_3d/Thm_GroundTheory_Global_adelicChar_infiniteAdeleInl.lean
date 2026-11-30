-- Prove2me | Theorems.hex_00.hex_3d.Thm_GroundTheory_Global_adelicChar_infiniteAdeleInl
-- name    : GroundTheory.Global.adelicChar_infiniteAdeleInl
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:45:15.891787+00:00
-- url     : https://prove2.me/theorems/003d02d7-50bd-5ba0-bd5d-bb9fa06f46b8
-- title:
--   Global: adelic Char infinite Adele Inl
-- statement:
--   The Global construction uses the adelic Char infinite Adele Inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L170-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L170-L176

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

theorem GroundTheory.Global.adelicChar_infiniteAdeleInl (x : InfiniteAdeleRing K) :
    adelicChar K (infiniteAdeleInl x) = ∏ w : InfinitePlace K, infiniteAdelicChar K w (x w) := by sorry
