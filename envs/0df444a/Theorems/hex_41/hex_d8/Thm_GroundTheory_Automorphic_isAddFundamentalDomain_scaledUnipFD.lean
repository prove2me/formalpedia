-- Prove2me | Theorems.hex_41.hex_d8.Thm_GroundTheory_Automorphic_isAddFundamentalDomain_scaledUnipFD
-- name    : GroundTheory.Automorphic.isAddFundamentalDomain_scaledUnipFD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:01:30.924022+00:00
-- url     : https://prove2.me/theorems/41d86521-66ac-5f65-b502-a73d33bc8663
-- title:
--   Automorphic: is Add Fundamental Domain scaled Unip FD
-- statement:
--   The Automorphic construction uses the is Add Fundamental Domain scaled Unip FD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L140-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L140-L143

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

theorem GroundTheory.Automorphic.isAddFundamentalDomain_scaledUnipFD (hM : 0 < M) :
    IsAddFundamentalDomain (unipLattice K n r) (scaledUnipFD K n r M) (unipMeasure K n r) := by sorry
