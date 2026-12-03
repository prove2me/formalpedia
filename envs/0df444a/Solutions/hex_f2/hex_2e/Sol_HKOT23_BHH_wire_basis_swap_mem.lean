-- Prove2me | solution 1 for HKOT23.BHH.wire_basis_swap_mem
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:08:59.547886+00:00
-- url     : https://prove2.me/submissions/83ea352d-a7d3-40ab-b14a-810900fd7e57

import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_91.hex_e0.Def_HKOT23Verified_HKOT23ControlledRegister
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_3d.hex_0d.Def_HKOT23Verified_HKOT23HypercubeSwaps
import Definitions.hex_3c.hex_41.Def_HKOT23Verified_HKOT23PatternControlledGate
import Definitions.hex_61.hex_13.Def_HKOT23Verified_HKOT23WirePermutations
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.LinearAlgebra.Matrix.Permutation
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_3d.hex_57.Thm_HKOT23_BHH_multiControlUnitary_mem_smallGate
import Theorems.hex_fa.hex_76.Thm_HKOT23_BHH_patternControlUnitary_entry
import Theorems.hex_cd.hex_19.Thm_HKOT23_BHH_wirePermutation_mem_smallGate
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH









theorem small_gate_mem_generated {k b : ℕ} (hk : 1 ≤ k) (hk2 : k ≤ 2)
    (U : Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin b) :
    registerEmbeddingHom w U ∈ smallGateGeneratedGroup b := by
  exact Subgroup.subset_closure ⟨k,hk,hk2,U,w,rfl⟩





end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
open scoped Matrix

namespace HKOT23.BHH



theorem basisPermutationHom_entry {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (x y : α) :
    (basisPermutationHom σ).val x y=if x=σ y then 1 else 0 := by
  classical
  simp [basisPermutationHom,Equiv.Perm.permMatrix,Equiv.toPEquiv_apply,
    PEquiv.toMatrix,Equiv.eq_symm_apply,eq_comm]







theorem flipSetEquiv_empty (b : ℕ) : flipSetEquiv (∅ : Finset (Fin b))=1 := by
  ext x i
  simp [flipSetEquiv]

theorem flipSetEquiv_insert {b : ℕ} (s : Finset (Fin b)) (i : Fin b) (hi : i ∉ s) :
    flipSetEquiv (insert i s)=flipSetEquiv {i}*flipSetEquiv s := by
  ext x j
  by_cases h : j=i
  · subst j; simp [flipSetEquiv,hi]
  · simp [flipSetEquiv,h]

theorem flipSetEquiv_singleton_mem_smallGate {b : ℕ} (i : Fin b) :
    basisPermutationHom (flipSetEquiv {i}) ∈ smallGateGeneratedGroup b := by
  classical
  let g := pauliXApp i
  have hg := small_gate_mem_generated (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    (⟨g.gate.mat,g.mem.1⟩ : Matrix.unitaryGroup (Qubits 1) ℂ) g.wires
  have he : basisPermutationHom (flipSetEquiv {i})=
      registerEmbeddingHom g.wires ⟨g.gate.mat,g.mem.1⟩ := by
    apply Subtype.ext
    ext x y
    rw [basisPermutationHom_entry]
    change (if x=flipSetEquiv {i} y then (1:ℂ) else 0)=
      embedOp (pauliXApp i).gate.mat (pauliXApp i).wires x y
    rw [pauliXApp,embedOp_gate1App_entry]
    have heq : x=flipSetEquiv {i} y ↔
        (∀ j,j ≠ i → x j=y j) ∧ x i= !y i := by
      constructor
      · intro h; subst x; simp [flipSetEquiv]
      · rintro ⟨hoff,hi⟩
        funext j
        by_cases h : j=i
        · subst j; simpa [flipSetEquiv] using hi
        · simpa [flipSetEquiv,h] using hoff j h
    simp only [heq]
    by_cases hoff : ∀ j,j ≠ i → x j=y j
    · rw [if_pos hoff]
      cases hx : x i <;> cases hy : y i <;> simp [hx,hy,pauliX] <;> exact hoff
    · simp [hoff]
  exact he.symm ▸ hg

/-- Arbitrary positive/negative control patterns can be selected using
only one-qubit X gates; no extra qubit is used. -/
theorem flipSetEquiv_mem_smallGate {b : ℕ} (s : Finset (Fin b)) :
    basisPermutationHom (flipSetEquiv s) ∈ smallGateGeneratedGroup b := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [flipSetEquiv_empty,map_one]; exact Subgroup.one_mem _
  | @insert i s hi ih =>
    rw [flipSetEquiv_insert s i hi,map_mul]
    exact Subgroup.mul_mem _ (flipSetEquiv_singleton_mem_smallGate i) ih

end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms

namespace HKOT23.BHH

















theorem patternControlUnitary_mem_smallGate {n : ℕ} (pat : Qubits n)
    (U : Matrix.unitaryGroup Bool ℂ) :
    patternControlUnitary pat U ∈ smallGateGeneratedGroup (n+1) := by
  have h := flipSetEquiv_mem_smallGate (patternFlipSet pat)
  have h' : basisPermutationHom ((flipSetEquiv (patternFlipSet pat))⁻¹) ∈
      smallGateGeneratedGroup (n+1) := by
    rw [map_inv]
    exact Subgroup.inv_mem _ h
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _
    (flipSetEquiv_mem_smallGate _) (multiControlUnitary_mem_smallGate n U))
    h'





end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives

namespace HKOT23.BHH

theorem patternControl_pauliX_eq_swap {n : ℕ} (pat : Qubits n) :
    patternControlUnitary pat ⟨pauliX,pauliX_mem_unitaryGroup⟩=
      basisPermutationHom (Equiv.swap (Fin.cons false pat) (Fin.cons true pat)) := by
  classical
  apply Subtype.ext
  ext x y
  obtain ⟨t,r,rfl⟩ : ∃ t r,x=Fin.cons t r := ⟨x 0,Fin.tail x,(Fin.cons_self_tail x).symm⟩
  obtain ⟨u,s,rfl⟩ : ∃ u s,y=Fin.cons u s := ⟨y 0,Fin.tail y,(Fin.cons_self_tail y).symm⟩
  rw [patternControlUnitary_entry,basisPermutationHom_entry]
  cases t <;> cases u <;> by_cases hr : r=pat <;> by_cases hs : s=pat <;>
    by_cases hrs : r=s <;>
    simp [Equiv.swap_apply_def,Fin.cons_inj,pauliX,Matrix.one_apply,hr,hs,hrs] <;> aesop



theorem head_basis_swap_mem {n : ℕ} (r : Qubits n) (t u : Bool) :
    Equiv.swap (Fin.cons t r) (Fin.cons u r) ∈ generatedBasisPermutations (n+1) := by
  classical
  by_cases h : t=u
  · subst u; rw [Equiv.swap_self]; exact (generatedBasisPermutations (n+1)).one_mem
  · have hh := patternControlUnitary_mem_smallGate r ⟨pauliX,pauliX_mem_unitaryGroup⟩
    rw [patternControl_pauliX_eq_swap] at hh
    cases t <;> cases u
    · exact False.elim (h rfl)
    · exact hh
    · change basisPermutationHom (Equiv.swap (Fin.cons true r : Qubits (n+1))
        (Fin.cons false r)) ∈ smallGateGeneratedGroup (n+1)
      rw [Equiv.swap_comm]
      exact hh
    · exact False.elim (h rfl)



end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
theorem solution {n : ℕ} (i : Fin (n+1)) (x y : Qubits (n+1))
    (hxy : ∀ j,j ≠ i → x j=y j) :
    Equiv.swap x y ∈ HKOT23.BHH.generatedBasisPermutations (n+1) := by
  classical
  let σ := HKOT23.BHH.wirePermutation (Equiv.swap 0 i)
  have hσ : σ ∈ HKOT23.BHH.generatedBasisPermutations (n+1) := HKOT23.BHH.wirePermutation_mem_smallGate _
  have htail : Fin.tail (σ.symm x)=Fin.tail (σ.symm y) := by
    funext j
    change x (Equiv.swap 0 i j.succ)=y (Equiv.swap 0 i j.succ)
    apply hxy
    simp [Equiv.swap_apply_eq_iff]
  have hh := HKOT23.BHH.head_basis_swap_mem (Fin.tail (σ.symm x)) ((σ.symm x) 0) ((σ.symm y) 0)
  have heq : Fin.cons ((σ.symm y) 0) (Fin.tail (σ.symm x))=σ.symm y := by
    rw [htail,Fin.cons_self_tail]
  rw [heq,Fin.cons_self_tail] at hh
  have h := (HKOT23.BHH.generatedBasisPermutations (n+1)).mul_mem
    ((HKOT23.BHH.generatedBasisPermutations (n+1)).mul_mem hσ hh)
    ((HKOT23.BHH.generatedBasisPermutations (n+1)).inv_mem hσ)
  have he : σ*Equiv.swap (σ.symm x) (σ.symm y)*σ⁻¹=Equiv.swap x y := by
    rw [Equiv.mul_swap_eq_swap_mul,mul_inv_cancel_right]
    simp
  exact he ▸ h
