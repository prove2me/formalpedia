-- Prove2me | Theorems.hex_3e.hex_a5.Thm_GroundTheory_Global_localAdelicChar_coe
-- name    : GroundTheory.Global.localAdelicChar_coe
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:44:53.707134+00:00
-- url     : https://prove2.me/theorems/3ea548c1-36ba-58e6-af76-9f05b1d75b36
-- title:
--   Global: local Adelic Char coe
-- statement:
--   The Global construction uses the local Adelic Char coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L232-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L232-L235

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

theorem GroundTheory.Global.localAdelicChar_coe (v : HeightOneSpectrum (𝓞 K)) {k : K}
    (hk' : ∀ u ≠ v, (k : u.adicCompletion K) ∈ localInvDifferent u) :
    localAdelicChar K v k = 𝐞 (Algebra.trace ℚ K k) := by sorry
