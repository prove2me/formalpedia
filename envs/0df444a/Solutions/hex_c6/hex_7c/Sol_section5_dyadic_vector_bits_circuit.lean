-- Prove2me | solution 1 for section5_dyadic_vector_bits_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T20:13:14.645595+00:00
-- url     : https://prove2.me/submissions/6ba78ca5-dec3-4858-a97c-a5af76fd9c23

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
import Definitions.hex_f6.hex_6c.Def_Section5Verified_Section5DyadicBitOutput
import Mathlib
import Theorems.hex_df.hex_e6.Thm_section5_clean_batch_all
import Theorems.hex_d5.hex_db.Thm_section5_dyadic_offset_bits_circuit
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives
theorem solution {m r N d b : ℕ}
    (data : Fin r ↪ Fin m) (src : Fin N → Fin (d+1) ↪ Fin r)
    (dst : Fin N → Fin (b+1) ↪ Fin m) (s : ℕ) (hfit : s+(b+1) ≤ d+1)
    (hpair : ∀ i j, i ≠ j → ∀ e f, dst i e ≠ dst j f)
    (hdata : ∀ i j e, data j ≠ dst i e) :
    ∃ c : Circuit gatesRev m, c.size ≤ 2*(b+1)*N ∧
      ∀ z : Qubits m, (∀ i e, z (dst i e)=false) →
        ∃ z' : Qubits m, act c.unitary (ket z)=ket z' ∧
          (∀ j, (∀ i, j ∉ Set.range (dst i)) → z' j=z j) ∧
          ∀ i, z' ∘ dst i=section5_dyadic_offset_bits s b hfit (z ∘ data ∘ src i) := by
  classical
  let aux : Fin 0 → Fin m := Fin.elim0
  have hblocks : ∀ i : Fin N, ∃ c : Circuit gatesRev m,
      c.size ≤ 2*(b+1) ∧
      ∀ z : Qubits m, (∀ j, z (aux j)=false) → (∀ e, z (dst i e)=false) →
        ∃ z' : Qubits m, act c.unitary (ket z)=ket z' ∧
          (∀ j, j ∉ Set.range (dst i) → z' j=z j) ∧
          z' ∘ dst i=section5_dyadic_offset_bits s b hfit (z ∘ data ∘ src i) := by
    intro i
    obtain ⟨c,hc,hact⟩ := section5_dyadic_offset_bits_circuit ((src i).trans data) (dst i)
      s hfit (fun e f => hdata i _ f)
    refine ⟨c,hc,?_⟩
    intro z hza hz0
    refine ⟨Thm410Router.updateOn (dst i) z
      (section5_dyadic_offset_bits s b hfit (z ∘ data ∘ src i)),hact z hz0,?_,?_⟩
    · intro j hj
      exact Thm410Router.updateOn_apply_not_mem (dst i) z _ hj
    · funext e
      exact Thm410Router.updateOn_apply_emb (dst i) z _ e
  choose cs hs ha using hblocks
  obtain ⟨c,hc,hact⟩ := section5_clean_batch_all cs dst data aux hs hpair hdata
    (fun i j => Fin.elim0 j) (fun z => z)
    (fun i z => section5_dyadic_offset_bits s b hfit (z ∘ src i)) ha
  exact ⟨c,hc,fun z hz0 => hact z (fun j => Fin.elim0 j) hz0⟩
