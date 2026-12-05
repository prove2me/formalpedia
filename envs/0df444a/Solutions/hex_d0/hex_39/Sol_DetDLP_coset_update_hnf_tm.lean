-- Prove2me | solution 1 for DetDLP.coset_update_hnf_tm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:26:48.154281+00:00
-- url     : https://prove2.me/submissions/2c4305ed-15cf-4de8-ba73-483becb76498

import Theorems.hex_81.hex_cb.Thm_DetDLP_coset_intersection_hnf_machine
import Mathlib
import Definitions.hex_4f.hex_12.Def_DetDLP_FilterAndCoset

set_option autoImplicit false
namespace DetDLP

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation

/-- Polynomial-time deterministic Kannan–Bachem HNF coset-update machine (Lemma 4.4(a), p. 17):
given canonical modular affine coset representation `(x0, B)` with `IsModularLatticeBasis Mlab B`
and a new congruence `aᵀ x ≡ c0 (mod Mlab)` whose intersection `A'` with `A` is nonempty,
computes in `poly(N, log Mlab)` time and space an updated lower-triangular column-HNF modular
lattice basis `(x0', B')` representing `A'`. -/
theorem _root_.solution :
    ∃ (M : PrimitiveMachine) (out : Fin M.tapeCount) (K : ℕ),
      ∀ (Mlab N : ℕ) [NeZero Mlab], 2 ≤ Mlab → 1 ≤ N →
        ∀ (x0 : Fin N → ZMod Mlab) (B : Matrix (Fin N) (Fin N) ℤ)
          (a : Fin N → ZMod Mlab) (c0 : ZMod Mlab),
          IsModularLatticeBasis Mlab B →
          let A := affineCoset Mlab x0 B
          let A' := {x ∈ A | ∑ i : Fin N, a i * x i = c0}
          A'.Nonempty →
          ∃ (x0' : Fin N → ZMod Mlab) (B' : Matrix (Fin N) (Fin N) ℤ),
            IsModularLatticeBasis Mlab B' ∧
            affineCoset Mlab x0' B' = A' ∧
            RunsWithin M out
              (encodeCosetUpdateInput Mlab (fun i => (x0 i).val) B (fun i => (a i).val) c0.val)
              (encodeCosetRep (fun i => (x0' i).val) B')
              (polyBound K (N + bitLen Mlab))
              (polyBound K (N + bitLen Mlab)) := by
  first | exact (_root_.DetDLP.coset_intersection_hnf_machine) | apply _root_.DetDLP.coset_intersection_hnf_machine <;> assumption

end DetDLP
