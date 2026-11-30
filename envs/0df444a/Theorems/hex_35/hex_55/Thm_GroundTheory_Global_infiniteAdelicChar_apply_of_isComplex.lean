-- Prove2me | Theorems.hex_35.hex_55.Thm_GroundTheory_Global_infiniteAdelicChar_apply_of_isComplex
-- name    : GroundTheory.Global.infiniteAdelicChar_apply_of_isComplex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:17:15.850166+00:00
-- url     : https://prove2.me/theorems/35559469-5011-50b9-99cd-6da8d3f4e185
-- title:
--   Global: infinite Adelic Char apply of is Complex
-- statement:
--   The Global construction uses the infinite Adelic Char apply of is Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L157-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L157-L160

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

theorem GroundTheory.Global.infiniteAdelicChar_apply_of_isComplex {w : InfinitePlace K} (hw : IsComplex w)
    (z : w.Completion) :
    infiniteAdelicChar K w z = 𝐞 (-(2 * (extensionEmbedding w z).re)) := by sorry
