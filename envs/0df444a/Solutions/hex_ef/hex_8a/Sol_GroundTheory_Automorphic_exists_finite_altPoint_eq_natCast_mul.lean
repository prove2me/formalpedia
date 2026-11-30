-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_finite_altPoint_eq_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:09:28.789143+00:00
-- url     : https://prove2.me/submissions/292157a2-f144-4829-9dc4-de303b236708

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
import Theorems.hex_eb.hex_b4.Thm_GroundTheory_Automorphic_exists_finite_sum_eq_natCast_mul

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
theorem _root_.solution (hM : 0 < M) {k : ℕ} (y : Fin k → UPos n r → 𝔸[K])
    (hy : ∀ i, y i ∈ scaledUnipFD K n r M) (ε : Fin k → Bool) (p : UPos n r) :
    ∃ a ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K,
      ((altPoint y ε) p).2 = (M : FiniteAdeleRing (𝓞 K) K) * a := by
  classical
  have : altPoint y ε = ∑ i ∈ Finset.univ.filter (fun i => ε i = true), y i := by
    rw [altPoint, Finset.sum_filter]
  rw [this]
  exact exists_finite_sum_eq_natCast_mul hM _ y (fun i _ => hy i) p
end GroundTheory.Automorphic
