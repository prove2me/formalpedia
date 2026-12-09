-- Prove2me | solution 1 for KedlayaUmans.FrobeniusLift.eq_6_1
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:06:02.660959+00:00
-- url     : https://prove2.me/submissions/5ee50b4b-7bf1-43a0-bf20-d9a1ce4e3281

import Mathlib
import Definitions.hex_9b.hex_d7.Def_KedlayaUmans_FrobeniusLift_Setup
import Definitions.hex_81.hex_70.Def_KedlayaUmans_FrobeniusLift_LiftProject

open Polynomial

namespace KUSolE61
open KedlayaUmans.FrobeniusLift

lemma node_injOn (p : ℕ) [Fact p.Prime] (P : (ZMod p)[X]) [Fact (Irreducible P)]
    (m d : ℕ) (hd : 1 ≤ d) (hmd : m ^ 2 * d < h p P)
    (η : K p P) (hη : IsPrimitiveRoot η (h p P - 1)) :
    Set.InjOn (node p P m η) (Finset.univ : Finset (Fin m)) := by
  intro i _ j _ hij
  unfold node at hij
  have hm : m ≤ h p P - 1 := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    · have : m ≤ m ^ 2 * d := by
        calc m ≤ m ^ 2 := by nlinarith
          _ ≤ m ^ 2 * d := Nat.le_mul_of_pos_right _ (by omega)
      omega
  exact Fin.ext (hη.pow_inj (by omega) (by omega) hij)

end KUSolE61

open KedlayaUmans.FrobeniusLift in
theorem solution (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Fintype F] [CharP F p]
    (P : (ZMod p)[X]) [Fact (Irreducible P)]
    (m d : ℕ) (hd : 1 ≤ d) (hmd : m ^ 2 * d < h p P)
    (η : K p P) (hη : IsPrimitiveRoot η (h p P - 1)) (α : Fin m → F) :
    (∀ (i : ℕ) (a : F),
        sigma p F P i (algebraMap F (R p F P) (sigmaInv p F P i a)) = algebraMap F (R p F P) a) ∧
      (gAlpha p F P η α).natDegree ≤ m - 1 ∧
      ∀ i : Fin m, (gAlpha p F P η α).eval (ι p F P η ^ (i : ℕ)) =
        algebraMap F (R p F P) (sigmaInv p F P i (α i)) := by
  have hinj := KUSolE61.node_injOn p P m d hd hmd η hη
  refine ⟨?_, ?_, ?_⟩
  · intro i a
    unfold sigma sigmaInv
    rw [iterateFrobenius_def, ← map_pow, ← iterateFrobenius_def (R := F),
      ← coe_iterateFrobeniusEquiv, RingEquiv.apply_symm_apply]
  · unfold gAlpha
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_map_le) ?_)
    rw [Lagrange.natDegree_basis hinj (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  · intro i
    unfold gAlpha
    rw [eval_finsetSum, Finset.sum_eq_single i]
    · rw [eval_mul, eval_C, ← map_pow, eval_map, eval₂_at_apply]
      have : η ^ (i : ℕ) = node p P m η i := rfl
      rw [this, Lagrange.eval_basis_self hinj (Finset.mem_univ i), map_one, mul_one]
    · intro j _ hji
      rw [eval_mul, eval_C, ← map_pow, eval_map, eval₂_at_apply]
      have : η ^ (i : ℕ) = node p P m η i := rfl
      rw [this, Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
