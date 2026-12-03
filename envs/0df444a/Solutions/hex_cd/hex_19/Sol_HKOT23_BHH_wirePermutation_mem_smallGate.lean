-- Prove2me | solution 1 for HKOT23.BHH.wirePermutation_mem_smallGate
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:06:55.608115+00:00
-- url     : https://prove2.me/submissions/445e730d-eb66-4f56-8ddf-7099d2529cb7

import Definitions.hex_f4.hex_63.Def_HKOT23Verified_HKOT23BasisPermutations
import Definitions.hex_67.hex_19.Def_HKOT23Verified_HKOT23GateGeneratedGroup
import Definitions.hex_61.hex_13.Def_HKOT23Verified_HKOT23WirePermutations
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_b0.hex_4b.Def_Section5Verified_Section5Routing
import Mathlib
import Mathlib.LinearAlgebra.Matrix.Permutation
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
import Theorems.hex_ff.hex_bf.Thm_section5_swap_gate_action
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















end HKOT23.BHH

end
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

theorem circuit_unitary_mem_smallGate {b : ℕ} (c : Circuit QuantumLTF.Membership.gates12 b) :
    (⟨c.unitary,circuit_unitary_mem_unitaryGroup c⟩ : Matrix.unitaryGroup (Qubits b) ℂ) ∈
      smallGateGeneratedGroup b := by
  induction c with
  | nil => exact Subgroup.one_mem _
  | cons g c ih =>
    have hg := small_gate_mem_generated g.mem.2.1 g.mem.2.2
      (⟨g.gate.mat,g.mem.1⟩ : Matrix.unitaryGroup (Qubits g.gate.arity) ℂ) g.wires
    have h := Subgroup.mul_mem _ ih hg
    convert h using 1
    exact Subtype.ext (circuit_unitary_cons g c)

theorem matrix_eq_basisPermutation_of_kets {b : ℕ}
    (A : Matrix (Qubits b) (Qubits b) ℂ) (σ : Equiv.Perm (Qubits b))
    (h : ∀ x,act A (ket x)=ket (σ x)) : A=(basisPermutationHom σ).val := by
  classical
  ext x y
  have he := congrArg (fun v => v x) (h y)
  change (A*ᵥ(Pi.single y (1:ℂ))) x=((Pi.single (σ y) (1:ℂ)) : Qubits b → ℂ) x at he
  rw [Matrix.mulVec_single] at he
  simpa [basisPermutationHom_entry,Pi.single_apply,eq_comm] using he



theorem wirePermutation_apply {b : ℕ} (σ : Equiv.Perm (Fin b)) (x : Qubits b) :
    wirePermutation σ x=x ∘ σ.symm := rfl



end HKOT23.BHH

end
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement

/-! Explicit swap circuits for the outcome-dependent compaction in Theorem 5.4. -/



theorem section5_swapFactorsAux_length {α : Type*} [DecidableEq α]
    (l : List α) (p : Equiv.Perm α) (hp : ∀ {x}, p x ≠ x → x ∈ l) :
    (Equiv.Perm.swapFactorsAux l p hp).val.length ≤ l.length := by
  induction l generalizing p with
  | nil => simp [Equiv.Perm.swapFactorsAux]
  | cons x l ih =>
    unfold Equiv.Perm.swapFactorsAux
    split_ifs with h
    · have hp' : ∀ {y}, p y ≠ y → y ∈ l := by
        intro y hy
        exact List.mem_of_ne_of_mem (fun heq => by subst y; exact hy h.symm) (hp hy)
      exact (ih p hp').trans (Nat.le_succ _)
    · have hp' : ∀ {y}, (Equiv.swap x (p x)*p) y ≠ y → y ∈ l := by
        intro y hy
        have hne := Equiv.Perm.ne_and_ne_of_swap_mul_apply_ne_self hy
        exact List.mem_of_ne_of_mem hne.2 (hp hne.1)
      exact Nat.succ_le_succ (ih _ hp')

theorem section5_permutation_short_swaps (p : ℕ) (σ : Equiv.Perm (Fin p)) :
    ∃ l : List (Equiv.Perm (Fin p)), l.prod = σ ∧
      (∀ τ ∈ l, Equiv.Perm.IsSwap τ) ∧ l.length ≤ p := by
  let l := Equiv.Perm.swapFactors σ
  refine ⟨l.val,l.property.1,l.property.2,?_⟩
  have h := section5_swapFactorsAux_length (Finset.univ.sort (· ≤ ·)) σ
    (by intro x _; simp)
  simpa only [l, Equiv.Perm.swapFactors, Finset.length_sort,
    Finset.card_univ, Fintype.card_fin] using h







theorem section5_viaEmbedding_swap {p m : ℕ} (e : Fin p ↪ Fin m) (i j : Fin p) :
    (Equiv.swap i j).viaEmbedding e = Equiv.swap (e i) (e j) := by
  classical
  apply Equiv.ext
  intro a
  by_cases ha : a ∈ Set.range e
  · obtain ⟨b,rfl⟩ := ha
    rw [Equiv.Perm.viaEmbedding_apply]
    exact e.injective.map_swap i j b
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ha]
    have hi : a ≠ e i := by rintro rfl; exact ha ⟨i,rfl⟩
    have hj : a ≠ e j := by rintro rfl; exact ha ⟨j,rfl⟩
    exact (Equiv.swap_apply_of_ne_of_ne hi hj).symm

theorem section5_routing_act_mul {m : ℕ}
    (A B : Matrix (Qubits m) (Qubits m) ℂ) (ψ : EuclideanSpace ℂ (Qubits m)) :
    act (A*B) ψ = act A (act B ψ) := by
  ext y
  exact congrFun (Matrix.mulVec_mulVec (WithLp.ofLp ψ) A B).symm y

theorem section5_swap_list_circuit {p m : ℕ} (e : Fin p ↪ Fin m)
    (l : List (Equiv.Perm (Fin p))) (hl : ∀ τ ∈ l, Equiv.Perm.IsSwap τ) :
    ∃ c : Circuit gates12 m, c.size ≤ l.length ∧
      ∀ x : Qubits m, act c.unitary (ket x) = ket (x ∘ l.prod.viaEmbedding e) := by
  classical
  induction l with
  | nil =>
    refine ⟨[],by simp [Circuit.size],?_⟩
    intro x
    have hp : (1 : Equiv.Perm (Fin p)).viaEmbedding e = 1 :=
      (Equiv.Perm.viaEmbeddingHom e).map_one
    simp [Circuit.unitary, act, List.prod_nil, hp]
  | cons τ l ih =>
    obtain ⟨c,hc,hact⟩ := ih (fun π hπ => hl π (List.mem_cons_of_mem τ hπ))
    obtain ⟨i,j,hij,rfl⟩ := hl τ List.mem_cons_self
    let g := section5_swap_gate (e i) (e j) (fun h => hij (e.injective h))
    refine ⟨g::c,Nat.succ_le_succ hc,?_⟩
    intro x
    have hu : Circuit.unitary (g::c) = c.unitary * embedOp g.gate.mat g.wires := by
      simp [Circuit.unitary, List.reverse_cons]
    rw [hu,section5_routing_act_mul,section5_swap_gate_action,hact]
    congr 1
    funext a
    rw [List.prod_cons]
    have hmul := (Equiv.Perm.viaEmbeddingHom e).map_mul (Equiv.swap i j) l.prod
    change (x ∘ Equiv.swap (e i) (e j) ∘ l.prod.viaEmbedding e) a =
      x (((Equiv.swap i j*l.prod).viaEmbedding e) a)
    rw [show ((Equiv.swap i j*l.prod).viaEmbedding e) =
      (Equiv.swap i j).viaEmbedding e*l.prod.viaEmbedding e from hmul,
      section5_viaEmbedding_swap]
    rfl

/-- An arbitrary permutation of an embedded block of `p` wires uses at most `p`
two-qubit SWAP gates, independently of the size of the ambient register. -/
theorem section5_embedded_wire_permutation {p m : ℕ} (e : Fin p ↪ Fin m)
    (σ : Equiv.Perm (Fin p)) :
    ∃ c : Circuit gates12 m, c.size ≤ p ∧
      ∀ x : Qubits m, act c.unitary (ket x) = ket (x ∘ σ.viaEmbedding e) := by
  obtain ⟨l,hl,hls,hlen⟩ := section5_permutation_short_swaps p σ
  obtain ⟨c,hc,hact⟩ := section5_swap_list_circuit e l hls
  exact ⟨c,hc.trans hlen,by simpa only [hl] using hact⟩















end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms Thm49Primitives
open scoped Matrix
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {b : ℕ} (σ : Equiv.Perm (Fin b)) :
    HKOT23.BHH.basisPermutationHom (HKOT23.BHH.wirePermutation σ) ∈ HKOT23.BHH.smallGateGeneratedGroup b := by
  classical
  obtain ⟨c,_,hc⟩ := section5_embedded_wire_permutation
    (Function.Embedding.refl (Fin b)) σ.symm
  have hvia : Equiv.Perm.viaEmbedding σ.symm (Function.Embedding.refl (Fin b))=σ.symm := by
    apply Equiv.ext
    intro i
    exact Equiv.Perm.viaEmbedding_apply σ.symm (Function.Embedding.refl (Fin b)) i
  have he : c.unitary=(HKOT23.BHH.basisPermutationHom (HKOT23.BHH.wirePermutation σ)).val := by
    apply HKOT23.BHH.matrix_eq_basisPermutation_of_kets
    intro x
    simpa only [hvia,HKOT23.BHH.wirePermutation_apply] using hc x
  have h := HKOT23.BHH.circuit_unitary_mem_smallGate c
  have hh : (⟨c.unitary,circuit_unitary_mem_unitaryGroup c⟩ :
      Matrix.unitaryGroup (Qubits b) ℂ)=HKOT23.BHH.basisPermutationHom (HKOT23.BHH.wirePermutation σ) := Subtype.ext he
  exact hh ▸ h
