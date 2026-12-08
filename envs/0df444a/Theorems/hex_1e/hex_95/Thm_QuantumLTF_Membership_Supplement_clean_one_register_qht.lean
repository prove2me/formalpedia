-- Prove2me | Theorems.hex_1e.hex_95.Thm_QuantumLTF_Membership_Supplement_clean_one_register_qht
-- name    : QuantumLTF.Membership.Supplement.clean_one_register_qht
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T18:55:09.526368+00:00
-- url     : https://prove2.me/theorems/1e95b722-a8dd-51b4-b0aa-fd72823f8221
-- title:
--   One-register forward Hermite circuit with zero-initialized workspace
-- statement:
--   On every unit superposition of degree states below D, one fixed circuit approximates the corresponding superposition of sampled Hermite functions tensored with zero workspace. At error δ the register size condition is M ≥ C D^(9/4) δ^(-13/4), and the elementary gate count is O(log³ M log(1/δ)). The error is a joint-state Euclidean norm and includes imperfect uncomputation.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, arXiv:2510.04929, Theorem 19 and Algorithm 2; clean workspace convention in Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.2, PDF pp. 62–63.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma


import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical

theorem QuantumLTF.Membership.Supplement.clean_one_register_qht :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ (a : ℕ) (U : Circuit gates12 (q+a)),
          (U.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ c : Fin D → ℂ, (∑ k, ‖c k‖^2) = 1 →
            ‖act U.unitary (∑ k : Fin D, c k •
                ket (Fin.append (natToBits q k) (fun _ : Fin a => false))) -
              ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+a) =>
                if ∀ j : Fin a, z (Fin.natAdd q j) = false then
                  discreteHermiteKet q k (z ∘ Fin.castAddEmb a) else 0)‖ ≤ δ := by sorry
