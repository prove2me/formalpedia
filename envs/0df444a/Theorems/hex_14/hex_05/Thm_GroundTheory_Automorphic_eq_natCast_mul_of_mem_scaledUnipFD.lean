-- Prove2me | Theorems.hex_14.hex_05.Thm_GroundTheory_Automorphic_eq_natCast_mul_of_mem_scaledUnipFD
-- name    : GroundTheory.Automorphic.eq_natCast_mul_of_mem_scaledUnipFD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:01:35.408834+00:00
-- url     : https://prove2.me/theorems/1405654d-0b1d-5df4-9d32-ac193e1dc089
-- title:
--   Automorphic: eq nat Cast mul of mem scaled Unip FD
-- statement:
--   The Automorphic construction uses the eq nat Cast mul of mem scaled Unip FD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L150-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusDifference.lean#L150-L155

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

theorem GroundTheory.Automorphic.eq_natCast_mul_of_mem_scaledUnipFD (hM : 0 < M) {X : UPos n r → 𝔸[K]}
    (hX : X ∈ scaledUnipFD K n r M) (p : UPos n r) :
    X p = (M : 𝔸[K]) * (algebraMap K 𝔸[K] ((M : K)⁻¹) * X p) ∧
      algebraMap K 𝔸[K] ((M : K)⁻¹) * X p ∈ GroundTheory.Global.fundamentalSet K := by sorry
