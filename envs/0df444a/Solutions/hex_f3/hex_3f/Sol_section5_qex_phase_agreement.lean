-- Prove2me | solution 1 for section5_qex_phase_agreement
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T20:04:10.851331+00:00
-- url     : https://prove2.me/submissions/d373d662-36ee-4b73-a8b2-9f72d72f0263

import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_6b.hex_66.Def_QuantumLTF_Membership_Supplement_band1D53
import Definitions.hex_c8.hex_04.Def_QuantumLTF_Membership_Supplement_bandKet
import Definitions.hex_0c.hex_22.Def_QuantumLTF_Membership_Supplement_bandWeight
import Definitions.hex_7c.hex_03.Def_QuantumLTF_Membership_Supplement_hermCoeff
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist
import Definitions.hex_9f.hex_3c.Def_QuantumLTF_Membership_disagree
import Definitions.hex_ef.hex_a0.Def_QuantumLTF_Membership_flatReg
import Definitions.hex_2c.hex_49.Def_QuantumLTF_Membership_ltf
import Definitions.hex_47.hex_25.Def_QuantumLTF_Membership_splitReg
import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma
import Mathlib
import Theorems.hex_e3.hex_43.Thm_section5_phase_amplitude_norm
import Theorems.hex_4e.hex_62.Thm_section5_qex_phase_disagreement
section
set_option autoImplicit false

open QAlgorithms QuantumLTF.Example QuantumLTF.Membership QuantumLTF.Membership.Supplement

/-! Lemma 5.1 for the exact QEX phase input and the public discrete Hermite kets. -/









theorem section5_qex_phase_input_norm {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) (q : ℕ) :
    ‖section5_qex_phase_input w q‖=1 := section5_phase_amplitude_norm w







end
set_option autoImplicit false
open MeasureTheory QAlgorithms QuantumLTF.Example QuantumLTF.Membership
theorem solution {n q : ℕ} (w u : EuclideanSpace ℝ (Fin n)) :
    ‖section5_qex_phase_input w q+section5_qex_phase_input u q‖^2 =
      4*∑ z : Qubits (n*q),
        if ltf w 0 (gridPoint z) = ltf u 0 (gridPoint z) then
          gridWeight z/(∑ x : Qubits (n*q), gridWeight x) else 0 := by
  classical
  have hZ : 0 < ∑ x : Qubits (n*q), gridWeight x :=
    Finset.sum_pos (fun x _ => Real.exp_pos _) Finset.univ_nonempty
  have htotal : (∑ z : Qubits (n*q), gridWeight z/(∑ x : Qubits (n*q), gridWeight x))=1 := by
    rw [← Finset.sum_div,div_self hZ.ne']
  have he := section5_qex_phase_disagreement (q := q) w u
  have hp := parallelogram_law_with_norm ℂ (section5_qex_phase_input w q) (section5_qex_phase_input u q)
  rw [section5_qex_phase_input_norm,section5_qex_phase_input_norm] at hp
  have hparts : (∑ z : Qubits (n*q),
      if ltf w 0 (gridPoint z) = ltf u 0 (gridPoint z) then
        gridWeight z/(∑ x : Qubits (n*q), gridWeight x) else 0)+
      (∑ z : Qubits (n*q),
      if ltf w 0 (gridPoint z) ≠ ltf u 0 (gridPoint z) then
        gridWeight z/(∑ x : Qubits (n*q), gridWeight x) else 0)=1 := by
    rw [← Finset.sum_add_distrib]
    convert htotal using 1
    apply Finset.sum_congr rfl
    intro z hz
    by_cases h : ltf w 0 (gridPoint z) = ltf u 0 (gridPoint z) <;> simp [h]
  nlinarith
