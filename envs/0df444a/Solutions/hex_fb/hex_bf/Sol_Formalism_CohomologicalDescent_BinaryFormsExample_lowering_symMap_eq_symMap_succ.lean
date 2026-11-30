-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.lowering_symMap_eq_symMap_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:01:31.263286+00:00
-- url     : https://prove2.me/submissions/493f36d8-c545-4f82-b2c2-de00968be860

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_8a.hex_6e.Thm_Formalism_CohomologicalDescent_Symmetrization_contract_apply_insertNth
import Theorems.hex_c2.hex_6f.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_succ_eq_sum_contract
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
theorem _root_.solution {k V P R : Type*} [CommRing k] [AddCommGroup V] [Module k V] [DecidableEq P] [DecidableEq R]
    [Fintype P] [Fintype R] (S : HidaSetting k V P R) (n : ℕ) (v : R × P) (z : Tens R P S.W n) :
    S.f v (S.mu n z) = S.mu (n + 1) (fun g => if g 0 = v then z (Fin.tail g) else 0) := by
  rw [symMap_succ_eq_sum_contract S n 0]
  have h1 : ∀ v' : R × P, contr k 0 v' (fun g : Fin (n + 1) → R × P => if g 0 = v then z (Fin.tail g) else 0) =
      if v' = v then z else 0 := by
    intro v'
    funext g
    rw [contract_apply_insertNth]
    by_cases hv : v' = v <;> simp [hv]
  rw [Finset.sum_congr rfl fun v' _ => by rw [h1 v']]
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · intro hv; exact absurd (Finset.mem_univ _) hv
end Formalism.CohomologicalDescent.BinaryFormsExample
