-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_finite_sum_eq_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:07:26.767345+00:00
-- url     : https://prove2.me/submissions/6429ab4c-ace1-414b-b8f5-fb2397ef33ac

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
import Theorems.hex_89.hex_0f.Thm_GroundTheory_Automorphic_exists_finite_eq_natCast_mul
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction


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
theorem _root_.solution (hM : 0 < M) {ι : Type*} (s : Finset ι)
    (y : ι → UPos n r → 𝔸[K]) (hy : ∀ i ∈ s, y i ∈ scaledUnipFD K n r M) (p : UPos n r) :
    ∃ a ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K,
      ((∑ i ∈ s, y i) p).2 = (M : FiniteAdeleRing (𝓞 K) K) * a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, zero_mem _, ?_⟩
    rw [Finset.sum_empty, mul_zero]
    rfl
  | insert i s hi ih =>
    obtain ⟨a, ha, hae⟩ := exists_finite_eq_natCast_mul hM (hy i (Finset.mem_insert_self i s)) p
    obtain ⟨b, hb, hbe⟩ := ih fun j hj => hy j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, add_mem ha hb, ?_⟩
    rw [Finset.sum_insert hi, Pi.add_apply,
      show (y i p + (∑ x ∈ s, y x) p).2 = (y i p).2 + ((∑ x ∈ s, y x) p).2 from rfl, hae, hbe,
      mul_add]
end GroundTheory.Automorphic
