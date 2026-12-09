-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.compile_physical_tomography_post
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:17:46.921614+00:00
-- url     : https://prove2.me/submissions/2f284dc8-ffab-4d67-b62d-3e344d2930b5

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

private theorem ket_entry {m : ℕ} (U : Matrix (Qubits m) (Qubits m) ℂ) (z y : Qubits m) :
    act U (ket z) y = U y z := by
  simp [act,ket,PiLp.single_apply,Matrix.mulVec,dotProduct,Fintype.sum_ite_eq']

private theorem ket_inj {m : ℕ} {a b : Qubits m}
    (h : ket a = ket b) : a = b := by
  by_contra hn
  have H := congrFun (congrArg WithLp.ofLp h) a
  simpa [ket,PiLp.single_apply,hn,Ne.symm hn] using H

private theorem chronological_apply {m : ℕ} (A B : Circuit gatesRev m)
    (u : EuclideanSpace ℂ (Qubits m)) :
    act (Circuit.unitary (A++B)) u = act B.unitary (act A.unitary u) := by
  simp only [Circuit.unitary,List.map_append,List.reverse_append,List.prod_append]
  simp [act,Matrix.mulVec_mulVec]

theorem solution {b m n a total : ℕ} (P : PureTomography b m)
    (hwidth : a+1 = P.width) (iota : Fin n → Qubits b)
    (post : Fin (P.seedBits+m*b+P.workspace) ↪ Fin total)
    (p : Fin (2*a+n+2) ↪ Fin total) (anc : Fin (2*a+n+3) ↪ Fin total)
    (dst : Fin (n*(a+1)) ↪ Fin total) (one temp : Fin total)
    (hp : ∀ i, p i ∉ Set.range post) (ha : ∀ i, anc i ∉ Set.range post)
    (hd : ∀ i, dst i ∉ Set.range post)
    (ho : one ∉ Set.range post) (ht : temp ∉ Set.range post)
    (hpa : ∀ i j, p i ≠ anc j) (htp : temp ∉ Set.range p) (hta : ∀ j, temp ≠ anc j)
    (hot : one ≠ temp) (hop : one ∉ Set.range p) (hpd : ∀ i, dst i ∉ Set.range p) :
    ∃ (C : Circuit gatesRev total) (π : Equiv.Perm (Qubits total))
      (postPerm : Equiv.Perm (Qubits (P.seedBits+m*b+P.workspace))),
      C.size ≤ P.post.size +
        (2*(16*(2*a+n+2)+6)*(n*(a+2)*(a+2)) + 3*(n*(a+1))) ∧
      (∀ z, act C.unitary (ket z) = ket (π z)) ∧
      (∀ z, act P.post.unitary (ket z) = ket (postPerm z)) ∧
      ∀ z : Qubits total, z one = true → z temp = false →
        (∀ j, z (anc j) = false) → (∀ j, z (p j) = false) → (∀ j, z (dst j) = false) →
        let decoded := postPerm (z ∘ post)
        let r : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
            (fun k => decoded (P.realWires (iota i) (k.cast hwidth))))
        let im : EuclideanSpace ℝ (Fin n) :=
          WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
            (fun k => decoded (P.imagWires (iota i) (k.cast hwidth))))
        (π z ∘ post = decoded) ∧
        (∀ k, k ∉ Set.range post → k ∉ Set.range p → k ∉ Set.range dst → π z k = z k) ∧
        (WithLp.toLp 2 (fun i => fpVal (a+1) P.fractionalBits
            (fun k => π z (dst (finProdFinEquiv (i,k))))) : EuclideanSpace ℝ (Fin n)) =
          if ‖im‖ ≤ ‖r‖ then r else im := by
  classical
  obtain ⟨perm,hperm⟩ := section5_reversible_circuit_permutation P.post
  obtain ⟨Pc,hPc,_,hPhys⟩ := embed_physical_circuit P.post post
  let realW (i : Fin n) (k : Fin (a+1)) := post (P.realWires (iota i) (k.cast hwidth))
  let imagW (i : Fin n) (k : Fin (a+1)) := post (P.imagWires (iota i) (k.cast hwidth))
  obtain ⟨Rc,hRc,hChoose⟩ :=
    reversible_choose_fixed_point_component P.fractionalBits realW imagW one temp p anc dst
      hpa htp hta hot hop
      (fun i j h => ht ⟨_,h⟩) (fun i j h => ht ⟨_,h⟩)
      (fun i j ⟨k,h⟩ => hp k ⟨_,h.symm⟩) (fun i j ⟨k,h⟩ => hp k ⟨_,h.symm⟩)
      hpd (fun i j k h => hd k ⟨_,h⟩) (fun i j k h => hd k ⟨_,h⟩)
  let C := Pc++Rc
  obtain ⟨π,hπ⟩ := section5_reversible_circuit_permutation C
  have localMat (x y : Qubits (P.seedBits+m*b+P.workspace)) :
      P.post.unitary y x = if y = perm x then 1 else 0 := by
    have H := congrFun (congrArg WithLp.ofLp (hperm x)) y
    change act P.post.unitary (ket x) y = ket (perm x) y at H
    rw [ket_entry] at H
    simpa [ket,PiLp.single_apply,eq_comm] using H
  refine ⟨C,π,perm,?_,hπ,hperm,?_⟩
  · simpa [C,Circuit.size,hPc] using Nat.add_le_add (le_of_eq hPc) hRc
  intro z hone htemp hanc hwork hout decoded r im
  let z' := updateOn post z (perm (z ∘ post))
  have Act : act Pc.unitary (ket z) = ket z' := by
    apply WithLp.ofLp_injective
    funext y
    change act Pc.unitary (ket z) y = ket z' y
    rw [ket_entry,hPhys perm localMat]
    simp [ket,PiLp.single_apply,z',eq_comm]
  have idle (i : Fin total) (h : i ∉ Set.range post) : z' i = z i :=
    updateOn_apply_not_mem _ _ _ h
  have onPost (i : Fin (P.seedBits+m*b+P.workspace)) : z' (post i) = decoded i :=
    updateOn_apply_emb _ _ _ _
  obtain ⟨z'',hz'',hkeep,hOut⟩ := hChoose z'
    ((idle _ ho).trans hone) ((idle _ ht).trans htemp)
    (fun j => (idle _ (ha j)).trans (hanc j)) (fun j => (idle _ (hp j)).trans (hwork j))
    (fun j => (idle _ (hd j)).trans (hout j))
  have E : z'' = π z := by
    apply ket_inj
    rw [← hz'',← Act,← chronological_apply]
    exact hπ z
  subst z''
  refine ⟨?_,fun i hi hp hd => (hkeep i hp hd).trans (idle i hi),?_⟩
  · funext i
    exact (hkeep _ (fun ⟨j,h⟩ => hp j ⟨i,h.symm⟩) (fun ⟨j,h⟩ => hd j ⟨i,h.symm⟩)).trans (onPost i)
  · have Hreal (i : Fin n) : z' ∘ realW i = fun k => decoded (P.realWires (iota i) (k.cast hwidth)) :=
      funext (fun k => onPost _)
    have Himag (i : Fin n) : z' ∘ imagW i = fun k => decoded (P.imagWires (iota i) (k.cast hwidth)) :=
      funext (fun k => onPost _)
    simp only [Hreal,Himag] at hOut
    change _ = (if ‖r‖ < ‖im‖ then im else r) at hOut
    rw [hOut]
    by_cases H : ‖r‖ < ‖im‖
    · simp [H,not_le_of_gt H]
    · simp [H,le_of_not_gt H]
