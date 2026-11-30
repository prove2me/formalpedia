-- Prove2me | Theorems.hex_0c.hex_bf.Thm_section5_dyadic_integer_reconstruction
-- name    : section5_dyadic_integer_reconstruction
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:17:09.284254+00:00
-- url     : https://prove2.me/theorems/0cbf594d-d45b-473e-bb8b-77b90d7d8130
-- title:
--   Conditional direction recovery from an integer matrix power
-- statement:
--   Let n≥1, A a complex integer matrix, L=2^(−q)op(A) self-adjoint, 0<ε<1, 2^(k+1)≥800n/ε and 2^f≥144n²4^(k+1)/ε. Let j maximize the column score of A^(k+1), let c_j be its larger real or imaginary column, and put r=2^(−(q+1)(k+1))c_j. If real unit w satisfies ‖L−ww*‖≤ε/2000, then $$Q_f(r)\ne0,\qquad\min_{s\in\{\pm1\}}\|Q_f(r)/\|Q_f(r)\|-sw\|\le\varepsilon/6.$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5IntegerSpectralBridge.lean, lines 197–211.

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
import Definitions.hex_76.hex_f6.Def_Section5Verified_Section5FixedPointQuantization
import Definitions.hex_00.hex_94.Def_Section5Verified_Section5IntegerMatrixBounds
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Definitions.hex_f8.hex_33.Def_Section5Verified_Section5PhaseRecovery
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Definitions.hex_a9.hex_b3.Def_Section5Verified_Section5QuantizedReconstruction
import Mathlib
import Theorems.hex_53.hex_91.Thm_section5_dyadic_max_score_column
import Theorems.hex_95.hex_a2.Thm_section5_integer_scaled_candidate
import Theorems.hex_d3.hex_e2.Thm_section5_power_column_estimator
import Theorems.hex_9c.hex_7d.Thm_section5_power_column_magnitude_bounds
import Theorems.hex_3a.hex_fb.Thm_section5_uniform_power_output_quantization
import Theorems.hex_d1.hex_5a.Thm_section5_unnormalized_real_recovery
set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace

theorem section5_dyadic_integer_reconstruction {n : ℕ} (hn : 1 ≤ n)
    (A : Section5IntegerMatrix n) (q k f : ℕ)
    (hA : IsSelfAdjoint (A.dyadicOperator q))
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hiter : 800*(n:ℝ)/ε ≤ (2:ℝ)^(k+1))
    (hbits : 144*(n:ℝ)^2*(4:ℝ)^(k+1)/ε ≤ (2:ℝ)^f)
    (j : Fin n)
    (hmax : ∀ i, (A.power (k+1)).columnScore i ≤ (A.power (k+1)).columnScore j)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1)
    (herror : ‖A.dyadicOperator q-rankOne ℂ (section5_complexify w) (section5_complexify w)‖ ≤ ε/2000) :
    let r := ((2:ℝ)^((q+1)*(k+1)))⁻¹ •
      (WithLp.toLp 2 (fun i => ((A.power (k+1)).realCandidateAt j i:ℝ)))
    section5_quantize_vector f r ≠ 0 ∧
      (‖NormedSpace.normalize (section5_quantize_vector f r)-w‖ ≤ ε/6 ∨
        ‖NormedSpace.normalize (section5_quantize_vector f r)+w‖ ≤ ε/6) := by sorry
