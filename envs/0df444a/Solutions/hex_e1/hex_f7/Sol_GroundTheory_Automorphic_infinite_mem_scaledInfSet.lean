-- Prove2me | solution 1 for GroundTheory.Automorphic.infinite_mem_scaledInfSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:06:10.75789+00:00
-- url     : https://prove2.me/submissions/6ca5f516-8d81-49db-8946-7e495d98b3a4

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
import Theorems.hex_14.hex_05.Thm_GroundTheory_Automorphic_eq_natCast_mul_of_mem_scaledUnipFD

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
namespace GroundTheory.Automorphic
theorem _root_.solution (hM : 0 < M) {X : UPos n r → 𝔸[K]}
    (hX : X ∈ scaledUnipFD K n r M) (p : UPos n r) : (X p).1 ∈ scaledInfSet K M := by
  obtain ⟨h1, h2⟩ := eq_natCast_mul_of_mem_scaledUnipFD hM hX p
  refine ⟨(algebraMap K 𝔸[K] ((M : K)⁻¹) * X p).1, subset_closure h2.1, ?_⟩
  conv_rhs => rw [h1]
  rfl
end GroundTheory.Automorphic
