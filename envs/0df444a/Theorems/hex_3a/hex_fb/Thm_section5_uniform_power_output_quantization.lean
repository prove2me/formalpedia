-- Prove2me | Theorems.hex_3a.hex_fb.Thm_section5_uniform_power_output_quantization
-- name    : section5_uniform_power_output_quantization
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-26T20:07:57.168832+00:00
-- url     : https://prove2.me/theorems/3afbb660-fe5c-4209-9e60-8773f31fa9cd
-- title:
--   Uniform quantization precision for powered-column output
-- statement:
--   Let n≥1, y∈C^n and t,f natural. Suppose 2^(−t)≤2n‖y‖≤2n·2^t, 0<ε<1 and 2^f≥144n²4^t/ε. Put r=2^(−t) times the larger-norm real or imaginary part of y, and let Q_f be downward dyadic quantization. Then $$Q_f(r)\ne0,\qquad\|Q_f(r)/\|Q_f(r)\|-r/\|r\|\|\le\varepsilon/24.$$
-- source:
--   Original auxiliary result supporting Krivcenko, Nguyen and de Wolf, Fast Quantum Algorithms for Learning Linear Threshold Functions, https://arxiv.org/html/2609.40331v3, Section 5; this metadata does not claim the paper states this auxiliary lemma verbatim. Exact formalization: Solutions/Section5PowerOutputPrecision.lean, lines 106–113.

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
import Definitions.hex_a9.hex_b3.Def_Section5Verified_Section5QuantizedReconstruction
import Mathlib
import Theorems.hex_8f.hex_ae.Thm_section5_quantize_relative_error
import Theorems.hex_ce.hex_c3.Thm_section5_scaled_power_output_bounds
set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace

theorem section5_uniform_power_output_quantization {n : ℕ} (hn : 1 ≤ n)
    (y : EuclideanSpace ℂ (Fin n)) (t f : ℕ)
    (hlo : (1/2:ℝ)^t ≤ 2*n*‖y‖) (hhi : ‖y‖ ≤ (2:ℝ)^t)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hprec : 144*(n:ℝ)^2*(4:ℝ)^t/ε ≤ (2:ℝ)^f) :
    let r := ((2:ℝ)^t)⁻¹ • section5_larger_real_part y
    section5_quantize_vector f r ≠ 0 ∧
      ‖NormedSpace.normalize (section5_quantize_vector f r)-NormedSpace.normalize r‖ ≤ ε/24 := by sorry
