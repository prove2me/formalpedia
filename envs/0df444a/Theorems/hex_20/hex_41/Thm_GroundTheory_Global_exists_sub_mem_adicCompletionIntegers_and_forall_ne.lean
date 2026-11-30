-- Prove2me | Theorems.hex_20.hex_41.Thm_GroundTheory_Global_exists_sub_mem_adicCompletionIntegers_and_forall_ne
-- name    : GroundTheory.Global.exists_sub_mem_adicCompletionIntegers_and_forall_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:52:24.620532+00:00
-- url     : https://prove2.me/theorems/2041651b-e7fb-59d8-b35b-75f9651229a3
-- title:
--   Global: exists sub mem adic Completion Integers and forall ne
-- statement:
--   The Global construction uses the exists sub mem adic Completion Integers and forall ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L184-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L184-L203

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

theorem GroundTheory.Global.exists_sub_mem_adicCompletionIntegers_and_forall_ne (v : HeightOneSpectrum (𝓞 K))
    (y : v.adicCompletion K) :
    ∃ k : K, y - k ∈ v.adicCompletionIntegers K ∧
      ∀ u ≠ v, (k : u.adicCompletion K) ∈ u.adicCompletionIntegers K := by sorry
