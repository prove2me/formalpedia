-- Prove2me | Theorems.hex_1b.hex_96.Thm_section5_qex_orientation_vote_margin
-- name    : section5_qex_orientation_vote_margin
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:36:51.850779+00:00
-- url     : https://prove2.me/theorems/1b969978-c178-4258-8ec4-2b20d11da45f
-- title:
--   Finite-grid error margin for the matching orientation
-- statement:
--   Let n≥1, q>0 and M=2^q≥1073741824n². Let w,u∈R^n be unit with ‖w−u‖≤1/6. For a grid example Z distributed according to normalized finite Gaussian weights, $$\Pr[\operatorname{ltf}_{w,0}(Z)\ne\operatorname{ltf}_{u,0}(Z)]\le7/32.$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5. Exact formalization: Solutions/Section5OrientationMargin.lean, lines 20–25. Uses the Gaussian-disagreement foundation by kmehltretter82, accepted Prove2Me submission f5f65d6e-b702-475a-bc3e-8683c2844aa9 (Apache-2.0), copied in Solutions/Section5GaussianDisagreementFoundation.lean.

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
import Definitions.hex_66.hex_25.Def_Section5Verified_Section5PhaseStateError
import Mathlib
import Theorems.hex_75.hex_90.Thm_section5_gaussian_disagreement_proved
import Theorems.hex_24.hex_76.Thm_section5_ideal_phase_distance_sq
import Theorems.hex_6f.hex_17.Thm_section5_normalized_phase_distance_eq_qex
import Theorems.hex_3d.hex_f8.Thm_section5_orientation_phase_error_small
import Theorems.hex_4e.hex_62.Thm_section5_qex_phase_disagreement
set_option autoImplicit false
open MeasureTheory QAlgorithms QuantumLTF.Example QuantumLTF.Membership

theorem section5_qex_orientation_vote_margin (n q : ℕ) (hn : 1 ≤ n) (hq : 0 < q)
    (hgrid : 1073741824*(n:ℝ)^2 ≤ (2:ℝ)^q)
    (w u : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1) (hu : ‖u‖=1) (hclose : ‖w-u‖ ≤ 1/6) :
    (∑ z : Qubits (n*q),
      if ltf w 0 (gridPoint z) ≠ ltf u 0 (gridPoint z) then
        gridWeight z/(∑ x : Qubits (n*q), gridWeight x) else 0) ≤ 7/32 := by sorry
