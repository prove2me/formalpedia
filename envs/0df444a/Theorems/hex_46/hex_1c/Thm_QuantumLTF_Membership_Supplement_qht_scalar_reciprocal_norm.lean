-- Prove2me | Theorems.hex_46.hex_1c.Thm_QuantumLTF_Membership_Supplement_qht_scalar_reciprocal_norm
-- name    : QuantumLTF.Membership.Supplement.qht_scalar_reciprocal_norm
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-12-06T12:20:34.585295+00:00
-- url     : https://prove2.me/theorems/461cf139-d11a-51f4-93c8-d267ae5b70db
-- title:
--   A reciprocal-grid bound on sampled Hermite squared masses
-- statement:
--   On a power-of-two grid of size M, the squared norm of the sampled one-variable Hermite function of degree at most M to the four-ninths power is bounded above by one plus a universal constant divided by M. This analytic bound is independent of the target circuit tolerance.
-- source:
--   Jain–Iyer–Somma–Bao–Jordan, Efficient Quantum Hermite Transform, arXiv:2510.04929, discrete Hermite quadrature in Section 3.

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

theorem QuantumLTF.Membership.Supplement.qht_scalar_reciprocal_norm :
    ∃ B : ℝ, 0 < B ∧
      ∀ q k : ℕ, (k:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) →
        ‖discreteHermiteKet q k‖^2 ≤ 1 + B/(2:ℝ)^q := by sorry
