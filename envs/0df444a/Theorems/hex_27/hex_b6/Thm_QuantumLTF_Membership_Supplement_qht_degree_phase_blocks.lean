-- Prove2me | Theorems.hex_27.hex_b6.Thm_QuantumLTF_Membership_Supplement_qht_degree_phase_blocks
-- name    : QuantumLTF.Membership.Supplement.qht_degree_phase_blocks
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-05T23:19:14.521551+00:00
-- url     : https://prove2.me/theorems/27b60701-a29e-5ff8-b2c3-4dec0923e8fb
-- title:
--   Compiled phase-estimation powers along the sampled Hermite eigenphase trajectory
-- statement:
--   Construct the Hadamard preparation, controlled oscillator evolution blocks, and final Fourier and register operations for forward Hermite degree estimation. The endpoint operations are exact on the ideal phase trajectory of each sampled Hermite function. Each controlled evolution is required to approximate only its corresponding step of that trajectory, at precision sufficient for a hybrid over the register width. The combined gate count has the desired Hermite scaling.
-- source:
--   Jain–Iyer–Somma–Bao–Jordan, Efficient Quantum Hermite Transform, arXiv:2510.04929, Theorem 5 and Lemma 27.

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

theorem QuantumLTF.Membership.Supplement.qht_degree_phase_blocks :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a →
          ∃ (before after : Circuit gates12 (q+(q+a)))
            (steps : List (Circuit gates12 (q+(q+a)))),
          ((before ++ steps.flatten ++ after).length : ℝ) ≤
            Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧ steps.length ≤ q ∧
          ∀ k : Fin D,
            let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            let erased := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if ∀ j : Fin (q+a), z (Fin.natAdd q j) = false then
                discreteHermiteKet q k (z ∘ Fin.castAddEmb (q+a)) else 0)
            ∃ path : ℕ → EuclideanSpace ℂ (Qubits (q+(q+a))),
              act before.unitary erased = path 0 ∧
              act after.unitary (path steps.length) = tagged ∧
              ∀ (j : ℕ) (hj : j < steps.length),
                ‖act (steps[j]).unitary (path j) - path (j+1)‖ ≤
                  δ / (2 * Real.sqrt D * (q+1)) := by sorry
