-- Prove2me | Theorems.hex_1f.hex_75.Thm_Section5OrientationLayout_canonical_orientation_success
-- name    : Section5OrientationLayout.canonical_orientation_success
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T21:09:01.788058+00:00
-- url     : https://prove2.me/theorems/1f751268-e9b1-50cc-aaf9-45ee27ec3182
-- title:
--   Conditional Born success of the canonical orientation circuit
-- statement:
--   Let n≥1, 2^q≥2^40n² and a,f natural. There exists a reversible circuit on the canonical orientation layout with $$|C|\le3(128(n+a+34)^4+1)+3+19(a+2)n.$$ For every fixed-point estimate x decoding to nonzero r, real unit w and 0<ε<1, assume min_{s=±1}‖r/‖r‖−sw‖≤ε/6. On the canonical reindexing of its clean estimate input tensored with three QEX states, the output readout v satisfies Pr[v≠0 and ‖v/‖v‖−w‖≤ε]≥27/32.
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5CanonicalOrientationSuccess.lean, lines 10–20. The Gaussian-disagreement foundation is credited to kmehltretter82, accepted Prove2Me submission f5f65d6e-b702-475a-bc3e-8683c2844aa9 (Apache-2.0), copied in Solutions/Section5GaussianDisagreementFoundation.lean.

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
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed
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
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
import Definitions.hex_27.hex_83.Def_Section5Verified_Section5ReindexedQEXLaw
import Definitions.hex_d1.hex_29.Def_Section5Verified_Section5ThreeQEXMeasurement
import Mathlib
import Theorems.hex_f5.hex_98.Thm_Section5OrientationLayout_canonical_orientation_circuit
import Theorems.hex_e7.hex_e8.Thm_section5_raw_orientation_success
import Theorems.hex_e5.hex_28.Thm_section5_reindexed_three_qex_probability
import Theorems.hex_7b.hex_4c.Thm_section5_reversible_circuit_permutation
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example
namespace Section5OrientationLayout
end Section5OrientationLayout
open Section5OrientationLayout

open Classical in
theorem Section5OrientationLayout.canonical_orientation_success (n q a f : ℕ) (hn : 1 ≤ n)
    (hgrid : (2:ℝ)^40*(n:ℝ)^2 ≤ (2:ℝ)^q) :
    ∃ c : Circuit gatesRev (Section5OrientationLayout.width n q a),
      c.size ≤ (128*(n+a+34)^4+1)*3+3+19*(a+2)*n ∧
      ∀ x : Fin n → Qubits (a+1), ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖=1 →
        Section5OrientationLayout.estimateVector f x ≠ 0 → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ flip : Bool,
        ‖(if flip then -NormedSpace.normalize (Section5OrientationLayout.estimateVector f x)
          else NormedSpace.normalize (Section5OrientationLayout.estimateVector f x))-w‖ ≤ ε/6 →
        probEvent (act c.unitary (section5_reindex_state (Section5OrientationLayout.split n q a)
          (tensorVec (ket (Section5OrientationLayout.estimateBits x)) (section5_three_qex_state (q:=q) w))))
          (fun z => Section5OrientationLayout.readout f z ≠ 0 ∧ ‖NormedSpace.normalize (Section5OrientationLayout.readout f z)-w‖ ≤ ε) ≥ 27/32 := by sorry
