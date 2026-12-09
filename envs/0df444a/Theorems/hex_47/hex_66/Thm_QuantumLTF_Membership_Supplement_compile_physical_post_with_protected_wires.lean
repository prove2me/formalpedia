-- Prove2me | Theorems.hex_47.hex_66.Thm_QuantumLTF_Membership_Supplement_compile_physical_post_with_protected_wires
-- name    : QuantumLTF.Membership.Supplement.compile_physical_post_with_protected_wires
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:20:50.98298+00:00
-- url     : https://prove2.me/theorems/476602d2-492c-58b2-80e9-79d96cc6dc3e
-- title:
--   Reversible tomography postprocessor on the complement of protected wires
-- statement:
--   Compile the decoder and component comparison in the complement of protected wires. Every protected output is unchanged and every other output depends only on the unprotected input.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Theorems.hex_e2.hex_78.Thm_QuantumLTF_Membership_Supplement_compile_physical_tomography_post
import Theorems.hex_a7.hex_7b.Thm_QuantumLTF_Membership_Supplement_prepare_one_flag
import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Theorems.hex_7b.hex_4c.Thm_section5_reversible_circuit_permutation
import Theorems.hex_a1.hex_00.Thm_QuantumLTF_Membership_Supplement_embed_physical_circuit
import Theorems.hex_56.hex_03.Thm_QuantumLTF_Membership_Supplement_reversible_choose_fixed_point_component

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1500000

open QAlgorithms QuantumLTF.Membership Thm410Router HKOT23
open QuantumLTF.Membership.Supplement Matrix

theorem QuantumLTF.Membership.Supplement.compile_physical_post_with_protected_wires {b m n a total : ℕ} (P : PureTomography b m)
    (hwidth : a+1 = P.width) (iota : Fin n → Qubits b)
    (post : Fin (P.seedBits+m*b+P.workspace) ↪ Fin total)
    (p : Fin (2*a+n+2) ↪ Fin total) (anc : Fin (2*a+n+3) ↪ Fin total)
    (dst : Fin (n*(a+1)) ↪ Fin total) (one temp : Fin total)
    (hp : ∀ i, p i ∉ Set.range post) (ha : ∀ i, anc i ∉ Set.range post)
    (hd : ∀ i, dst i ∉ Set.range post)
    (ho : one ∉ Set.range post) (ht : temp ∉ Set.range post)
    (locked : Set (Fin total))
    (lp : ∀ i, post i ∉ locked) (lw : ∀ i, p i ∉ locked) (la : ∀ i, anc i ∉ locked)
    (ld : ∀ i, dst i ∉ locked) (lo : one ∉ locked) (lt : temp ∉ locked)
    (hOneAnc : ∀ i, one ≠ anc i) (hOneDst : ∀ i, one ≠ dst i)
    (hpa : ∀ i j, p i ≠ anc j) (htp : temp ∉ Set.range p) (hta : ∀ j, temp ≠ anc j)
    (hot : one ≠ temp) (hop : one ∉ Set.range p) (hpd : ∀ i, dst i ∉ Set.range p) :
    ∃ (C : Circuit gatesRev total) (π : Equiv.Perm (Qubits total))
      (postPerm : Equiv.Perm (Qubits (P.seedBits+m*b+P.workspace))),
      C.size ≤ 1 + P.post.size +
        (2*(16*(2*a+n+2)+6)*(n*(a+2)*(a+2)) + 3*(n*(a+1))) ∧
      (∀ z, act C.unitary (ket z) = ket (π z)) ∧
      (∀ z, act P.post.unitary (ket z) = ket (postPerm z)) ∧
      (∀ z j, j ∈ locked → π z j = z j) ∧
      (∀ z z' : Qubits total, (∀ j, j ∉ locked → z j = z' j) →
        ∀ j, j ∉ locked → π z j = π z' j) ∧
      ∀ z : Qubits total, z one = false → z temp = false →
        (∀ j, z (anc j) = false) → (∀ j, z (p j) = false) → (∀ j, z (dst j) = false) →
        let decoded := postPerm (z ∘ post)
        let r : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
            (fun k => decoded (P.realWires (iota i) (k.cast hwidth))))
        let im : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
            (fun k => decoded (P.imagWires (iota i) (k.cast hwidth))))
        (π z ∘ post = decoded) ∧
        (∀ k, k ∉ Set.range post → k ∉ Set.range p → k ∉ Set.range dst → k ≠ one → π z k = z k) ∧
        (WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
            (fun k => π z (dst (finProdFinEquiv (i,k))))) : EuclideanSpace ℝ (Fin n)) =
          if ‖im‖ ≤ ‖r‖ then r else im := by sorry
