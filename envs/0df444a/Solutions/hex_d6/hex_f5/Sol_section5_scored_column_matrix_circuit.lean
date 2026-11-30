-- Prove2me | solution 1 for section5_scored_column_matrix_circuit
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T20:26:25.418899+00:00
-- url     : https://prove2.me/submissions/baaad8ed-b575-4d9c-98ec-fc558f2dbb0c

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
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_b1.hex_52.Def_Section5Verified_Section5RealCandidateCircuit
import Definitions.hex_02.hex_af.Def_Section5Verified_Section5ScoredColumnMatrix
import Definitions.hex_6c.hex_ee.Def_Section5Verified_Section5ScoredColumnSelection
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit
import Definitions.hex_f2.hex_cd.Def_Section5Verified_Section5TwosComplement
import Mathlib
import Theorems.hex_4d.hex_b4.Thm_section5_scored_column_selection_circuit
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Membership Thm49Primitives

/-! The selected payload is an actual maximal column of the original decoded
integer matrix. This connects the score/scan circuit to the direction decoder. -/



theorem section5_record_matrix_column_score {m n R b : ℕ} (p : Fin n → Fin R ↪ Fin m)
    (re im : Fin (n*(b+1)) ↪ Fin R) (z : Qubits m) (j : Fin n) :
    (section5_record_integer_matrix p re im z).columnScore j=
      section5_record_column_square p
        (fun i e => re (finProdFinEquiv (i,e))) (fun i e => im (finProdFinEquiv (i,e))) j z := by
  rfl



end
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives
theorem solution {m N R b : ℕ}
    (score : Fin (2*(N+1)+b+b+1) ↪ Fin R)
    (p : Fin (N+1) → Fin R ↪ Fin m)
    (re im : Fin ((N+1)*(b+1)) ↪ Fin R)
    (anc : Fin (2*(N+1)+b+b+1+1) ↪ Fin m) (t : Fin m)
    (ctrl : Fin N ↪ Fin m) (scanAnc : Fin 1 ↪ Fin m)
    (hpair : ∀ i j, i ≠ j → ∀ e f, p i e ≠ p j f)
    (hre : ∀ i f, re i ≠ score f) (him : ∀ i f, im i ≠ score f)
    (hpa : ∀ i e j, p i e ≠ anc j) (hpt : ∀ i e, p i e ≠ t) (hta : ∀ j, t ≠ anc j)
    (hctrl : ∀ i j e, ctrl i ≠ p j e)
    (hscan : ∀ i e j, p i e ≠ scanAnc j) (hca : ∀ i j, ctrl i ≠ scanAnc j) :
    ∃ c : Circuit gatesRev m,
      c.size ≤ ((16*(2*(N+1)+b+b+1)+6)*(((N+1)+(N+1))*(b+1)*(b+1)))*(N+1)+
        (16*(2*(N+1)+b+b+1)+1+7*R)*N ∧
      ∀ z : Qubits m,
        z t=false → (∀ j, z (anc j)=false) → (∀ i e, z (p i (score e))=false) →
        (∀ i, z (ctrl i)=false) → (∀ j, z (scanAnc j)=false) →
        ∃ z' : Qubits m, act c.unitary (ket z)=ket z' ∧
          (∃ winner : Fin (N+1),
            (∀ i, (section5_record_integer_matrix p re im z).columnScore i ≤
              (section5_record_integer_matrix p re im z).columnScore winner) ∧
            (∀ i, section5_integer_vector_read (re.trans (p 0)) z' i=
              (section5_record_integer_matrix p re im z).re i winner) ∧
            (∀ i, section5_integer_vector_read (im.trans (p 0)) z' i=
              (section5_record_integer_matrix p re im z).im i winner)) ∧
          ∀ j, (∀ i, j ∉ Set.range (p i)) → j ∉ Set.range ctrl → z' j=z j := by
  obtain ⟨c,hc,hact⟩ := section5_scored_column_selection_circuit score p
    (fun i e => re (finProdFinEquiv (i,e))) (fun i e => im (finProdFinEquiv (i,e)))
    anc t ctrl scanAnc hpair (fun i e f => hre _ f) (fun i e f => him _ f)
    hpa hpt hta hctrl hscan hca
  refine ⟨c,hc,?_⟩
  intro z hzt hza hzscore hzc hzs
  obtain ⟨z',hz',⟨winner,hpayload,hmax⟩,hoff⟩ := hact z hzt hza hzscore hzc hzs
  refine ⟨z',hz',⟨winner,?_,?_,?_⟩,hoff⟩
  · intro i
    simpa only [section5_record_matrix_column_score] using hmax i
  · intro i
    change section5_integer_bit_value (section5_twos_coefficient (b+1))
      (fun e => z' (p 0 (re (finProdFinEquiv (i,e)))))=
        section5_integer_bit_value (section5_twos_coefficient (b+1))
          (fun e => z (p winner (re (finProdFinEquiv (i,e)))))
    congr 1
    funext e
    apply hpayload
    rintro ⟨f,hf⟩
    exact hre _ f hf.symm
  · intro i
    change section5_integer_bit_value (section5_twos_coefficient (b+1))
      (fun e => z' (p 0 (im (finProdFinEquiv (i,e)))))=
        section5_integer_bit_value (section5_twos_coefficient (b+1))
          (fun e => z (p winner (im (finProdFinEquiv (i,e)))))
    congr 1
    funext e
    apply hpayload
    rintro ⟨f,hf⟩
    exact him _ f hf.symm
