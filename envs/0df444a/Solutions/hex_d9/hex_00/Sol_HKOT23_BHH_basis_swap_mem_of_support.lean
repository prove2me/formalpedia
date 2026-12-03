-- Prove2me | solution 1 for HKOT23.BHH.basis_swap_mem_of_support
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:10:42.902367+00:00
-- url     : https://prove2.me/submissions/f5c881d6-4907-44a2-bc86-c4b7221beb46

import Definitions.hex_3d.hex_0d.Def_HKOT23Verified_HKOT23HypercubeSwaps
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
import Theorems.hex_f2.hex_2e.Thm_HKOT23_BHH_wire_basis_swap_mem
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open QAlgorithms
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {n : ℕ} (s : Finset (Fin (n+1)))
    (x y : Qubits (n+1)) (h : ∀ i,i ∉ s → x i=y i) :
    Equiv.swap x y ∈ HKOT23.BHH.generatedBasisPermutations (n+1) := by
  classical
  induction s using Finset.induction_on generalizing x y with
  | empty =>
    have he : x=y := funext (fun i => h i (by simp))
    subst y
    rw [Equiv.swap_self]
    exact Subgroup.one_mem _
  | @insert i s hi ih =>
    let z := Function.update x i (y i)
    have hxz : Equiv.swap x z ∈ HKOT23.BHH.generatedBasisPermutations (n+1) := by
      apply HKOT23.BHH.wire_basis_swap_mem i
      intro j hj
      simp [z,Function.update_of_ne hj]
    have hzy : Equiv.swap z y ∈ HKOT23.BHH.generatedBasisPermutations (n+1) := by
      apply ih
      intro j hj
      by_cases hji : j=i
      · subst j; simp [z]
      · simpa [z,Function.update_of_ne hji] using h j (by simp [hji,hj])
    exact SubmonoidClass.swap_mem_trans (HKOT23.BHH.generatedBasisPermutations (n+1)) hxz hzy
