-- Prove2me | solution 1 for UpperTheory.eq_top_of_finite_circle_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:37:06.297849+00:00
-- url     : https://prove2.me/submissions/aa71fc49-614c-4a30-977d-4786e91929e7

import Mathlib
import Definitions.hex_ee.hex_c1.Def_Development_AutomorphicArithmetic_DivisorFrames_ClosedSubgroupEqTopOfDense
import Definitions.hex_b6.hex_f9.Def_Development_AutomorphicArithmetic_DivisorFrames_EqTopOfCircleSup
import Definitions.hex_30.hex_52.Def_Development_AutomorphicArithmetic_DivisorFrames_EqTopOfFiniteCircleSup
import Theorems.hex_aa.hex_50.Thm_UpperTheory_closed_subgroup_eq_top_of_dense
import Theorems.hex_89.hex_46.Thm_UpperTheory_eq_top_of_circle_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
namespace UpperTheory
theorem _root_.solution :
    ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] (M : Subgroup G), IsClosed (M : Set G) →
        (∀ μ : G →* Circle, Continuous μ → (∀ m ∈ M, μ m = 1) → μ = 1) →
        ∀ (ι : Type) (s : Finset ι) (c : ι → (Circle →* G)), (∀ i, Continuous (c i)) →
        (∀ W ∈ nhds (1 : G), ∃ O : OpenSubgroup G, ∀ o ∈ O, ∃ m ∈ M ⊔ ⨆ i ∈ s, (c i).range, ∃ w ∈ W, o = m * w) → M = ⊤ := by
  intro G _ _ _ M hM hμ ι s c hc
  classical
  induction s using Finset.induction_on generalizing M with
  | empty =>
    intro h
    refine UpperTheory.closed_subgroup_eq_top_of_dense G M hM hμ ?_
    simpa using h
  | insert a s ha ih =>
    intro h
    refine UpperTheory.eq_top_of_circle_sup G M hM hμ (c a) (hc a) ?_
    have hcl : IsClosed ((M ⊔ (c a).range : Subgroup G) : Set G) := by
      rw [Subgroup.mul_normal]
      refine hM.mul_right_of_isCompact ?_
      rw [MonoidHom.coe_range]
      exact isCompact_range (hc a)
    refine ih (M ⊔ (c a).range) hcl ?_ ?_
    · intro μ hμc hk
      exact hμ μ hμc fun m hm => hk m (Subgroup.mem_sup_left hm)
    · rw [Finset.iSup_insert, ← sup_assoc] at h
      exact h
end UpperTheory
