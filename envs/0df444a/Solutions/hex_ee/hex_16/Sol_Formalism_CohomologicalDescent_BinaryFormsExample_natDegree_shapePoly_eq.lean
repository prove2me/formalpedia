-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.natDegree_shapePoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:34:18.182534+00:00
-- url     : https://prove2.me/submissions/9563c15a-4086-41fe-aa55-4c413d2a33d4

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution {p i q : ℕ} {lam2 tau : Fin q → ℕ} (h : tau ∈ shapesAll p i lam2) :
    (shapePoly lam2 tau).natDegree = i := by
  unfold shapesAll at h
  rw [Finset.mem_filter, Fintype.mem_piFinset] at h
  have hb : ∀ a, lam2 a ≤ tau a := fun a => (Finset.mem_Icc.1 (h.1 a)).1
  have hsum := h.2.2.1
  unfold shapePoly
  rw [natDegree_prod_of_monic _ _ fun a _ => monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
  have : ∀ a : Fin q, (∏ j ∈ Finset.Ico (lam2 a) (tau a), (X - C ((j : ℤ) - (a.val : ℤ)) : ℤ[X])).natDegree =
      tau a - lam2 a := by
    intro a
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _,
      Finset.sum_congr rfl fun j _ => natDegree_X_sub_C _]
    simp
  rw [Finset.sum_congr rfl fun a _ => this a]
  have h2 : ∑ a, (tau a - lam2 a) + ∑ a, lam2 a = ∑ a, tau a := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Nat.sub_add_cancel (hb a)
  omega
end Formalism.CohomologicalDescent.BinaryFormsExample
