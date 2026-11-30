-- Prove2me | Theorems.hex_25.hex_ba.Thm_GroundTheory_Automorphic_mem_scaledUnipFD
-- name    : GroundTheory.Automorphic.mem_scaledUnipFD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:01:34.672732+00:00
-- url     : https://prove2.me/theorems/25ba5d22-91c5-5dc0-97eb-86f198fa9b1c
-- title:
--   Automorphic: mem scaled Unip FD
-- statement:
--   The Automorphic construction uses the mem scaled Unip FD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L97-L100

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {r M : ℕ}

theorem GroundTheory.Automorphic.mem_scaledUnipFD {X : UPos n r → 𝔸[K]} :
    X ∈ scaledUnipFD K n r M ↔
      ∀ p, algebraMap K 𝔸[K] ((M : K)⁻¹) * X p ∈ GroundTheory.Global.fundamentalSet K := by sorry
