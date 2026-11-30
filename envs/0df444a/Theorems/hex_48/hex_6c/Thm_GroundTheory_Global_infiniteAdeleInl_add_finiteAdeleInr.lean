-- Prove2me | Theorems.hex_48.hex_6c.Thm_GroundTheory_Global_infiniteAdeleInl_add_finiteAdeleInr
-- name    : GroundTheory.Global.infiniteAdeleInl_add_finiteAdeleInr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:08:58.178865+00:00
-- url     : https://prove2.me/theorems/486ca190-b763-459c-ad74-d0c6216ba846
-- title:
--   Global: infinite Adele Inl add finite Adele Inr
-- statement:
--   The Global construction uses the infinite Adele Inl add finite Adele Inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L105-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L105-L109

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

theorem GroundTheory.Global.infiniteAdeleInl_add_finiteAdeleInr (x : 𝔸[K]) :
    infiniteAdeleInl x.1 + finiteAdeleInr x.2 = x := by sorry
