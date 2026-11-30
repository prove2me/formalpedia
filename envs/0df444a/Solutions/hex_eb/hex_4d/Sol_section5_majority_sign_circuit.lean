-- Prove2me | solution 1 for section5_majority_sign_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T20:18:10.075615+00:00
-- url     : https://prove2.me/submissions/c4892ad3-ffdc-4074-acb8-218db7fbef3e

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_d2.hex_05.Def_QuantumLTF_Membership_Supplement_bitonicTrace54
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_c2.hex_8b.Def_QuantumLTF_Membership_Supplement_lcgSym54ArithV2
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_31.hex_5c.Def_QuantumLTF_Membership_Supplement_symBand54
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_94.hex_b3.Def_QuantumLTF_Membership_fpVal
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_cd.hex_c9.Def_Section5Verified_Section5FixedPointOutputCircuit
import Definitions.hex_d7.hex_29.Def_Section5Verified_Section5MajorityCircuit
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Mathlib
import Theorems.hex_7d.hex_14.Thm_section5_majority_circuit_action
import Theorems.hex_ea.hex_96.Thm_section5_vector_sign_output_circuit
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership

/-! Concrete reversible Boolean gates and their computational-basis semantics. -/































































theorem section5_boolean_circuit_append {m : ℕ} (c d : Circuit gatesRev m)
    (ψ : EuclideanSpace ℂ (Qubits m)) :
    act (Circuit.unitary (c++d)) ψ=act d.unitary (act c.unitary ψ) := by
  classical
  ext z
  simp only [Circuit.unitary,List.map_append,List.reverse_append,List.prod_append]
  exact congrFun (Matrix.mulVec_mulVec ψ _ _).symm z









end
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership
theorem solution {m n : ℕ} (a f : ℕ)
    (votes : Fin 3 ↪ Fin m) (ctrl : Fin m) (ht : ctrl ∉ Set.range votes)
    (input : Fin n → Fin (a+1) ↪ Fin m) (output : Fin n → Fin (a+2) ↪ Fin m)
    (anc : Fin (a+3) ↪ Fin m)
    (hpair : ∀ i j, i ≠ j → ∀ e b, output i e ≠ output j b)
    (hio : ∀ i j e b, input i e ≠ output j b)
    (hco : ∀ i e, ctrl ≠ output i e) (hca : ∀ e, ctrl ≠ anc e)
    (hoa : ∀ i e b, output i e ≠ anc b) (hic : ∀ i e, input i e ≠ ctrl) :
    ∃ c : Circuit gatesRev m, c.size ≤ 3+19*(a+2)*n ∧
      ∀ z : Qubits m, z ctrl=false → (∀ e, z (anc e)=false) → (∀ i e, z (output i e)=false) →
        ∃ z' : Qubits m, act c.unitary (ket z)=ket z' ∧
          (∀ j, j ≠ ctrl → (∀ i, j ∉ Set.range (output i)) → z' j=z j) ∧
          (WithLp.toLp 2 fun i => readFp (section5_msb_register (output i)) f z')=
            if section5_majority_bit (z (votes 0)) (z (votes 1)) (z (votes 2)) then
              -(WithLp.toLp 2 fun i => readFp (section5_msb_register (input i)) f z)
            else (WithLp.toLp 2 fun i => readFp (section5_msb_register (input i)) f z) := by
  classical
  obtain ⟨co,ho,hoa'⟩ := section5_vector_sign_output_circuit a f ctrl input output anc
    hpair hio hco hca hoa
  let cm := section5_majority_circuit votes ctrl ht
  have hcm : cm.length=3 := rfl
  refine ⟨cm++co,?_,?_⟩
  · simpa only [Circuit.size,List.length_append,hcm] using
      Nat.add_le_add_left ho 3
  · intro z hzc hza hzo
    let bit := section5_majority_bit (z (votes 0)) (z (votes 1)) (z (votes 2))
    let z1 := Function.update z ctrl bit
    have hz1 : act cm.unitary (ket z)=ket z1 := by
      rw [section5_majority_circuit_action,hzc,Bool.false_xor]
    have hz1anc : ∀ e, z1 (anc e)=false := by
      intro e
      exact (Function.update_of_ne (hca e).symm _ _).trans (hza e)
    have hz1out : ∀ i e, z1 (output i e)=false := by
      intro i e
      exact (Function.update_of_ne (hco i e).symm _ _).trans (hzo i e)
    have hinput (i : Fin n) :
        readFp (section5_msb_register (input i)) f z1=readFp (section5_msb_register (input i)) f z := by
      apply congrArg (fpVal (a+1) f)
      funext e
      exact Function.update_of_ne (hic i e.rev) _ _
    obtain ⟨z2,hz2,hoff,hval⟩ := hoa' z1 hz1anc hz1out
    refine ⟨z2,?_,?_,?_⟩
    · rw [section5_boolean_circuit_append,hz1,hz2]
    · intro j hj hc
      exact (hoff j hc).trans (Function.update_of_ne hj _ _)
    · have hbit : z1 ctrl=bit := Function.update_self _ _ _
      rw [hbit] at hval
      have hvec : (WithLp.toLp 2 fun i => readFp (section5_msb_register (input i)) f z1)=
          (WithLp.toLp 2 fun i => readFp (section5_msb_register (input i)) f z) := by
        ext i
        exact hinput i
      rw [hvec] at hval
      exact hval
