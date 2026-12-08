-- Prove2me | Theorems.hex_1e.hex_29.Thm_QuantumLTF_Membership_Supplement_qht_prepare_tagged_normalized
-- name    : QuantumLTF.Membership.Supplement.qht_prepare_tagged_normalized
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T18:50:17.901904+00:00
-- url     : https://prove2.me/theorems/1e29f297-0c8e-5ac6-b9fe-e4042f7e3993
-- title:
--   Tagged Hermite preparation with a normalized target
-- statement:
--   On a sufficiently fine centered Hermite grid, a single circuit coherently prepares the normalized sampled Hermite state for each input degree, with error at most one eighth of the requested tolerance. The degree tag is preserved exactly, and the norm error includes all work wires relative to the zero-work ideal output. The gate bound is cubic in the logarithm of the grid size and linear in the logarithm of the inverse tolerance.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, arXiv:2510.04929, Lemmas 21–26, for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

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

theorem QuantumLTF.Membership.Supplement.qht_prepare_tagged_normalized :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∃ P : Circuit gates12 (q+(q+a)),
          (P.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ k : Fin D,
            let input := 
              ket (Fin.append (natToBits q k) (fun _ : Fin (q+a) => false))
            let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            (∃ v : EuclideanSpace ℂ (Qubits (q+(q+a))),
              ‖v‖ = 1 ∧ tagged = (‖tagged‖ : ℂ) • v ∧
              ‖act P.unitary input - v‖ ≤ δ/8) ∧
            ∀ z : Qubits (q+(q+a)), z ∘ Fin.castAddEmb (q+a) ≠ natToBits q k →
              act P.unitary input z = 0 := by sorry
