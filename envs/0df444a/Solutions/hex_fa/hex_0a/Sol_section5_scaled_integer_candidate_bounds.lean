-- Prove2me | solution 1 for section5_scaled_integer_candidate_bounds
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-26T20:18:11.010781+00:00
-- url     : https://prove2.me/submissions/babf564a-e490-404c-892a-b321e99f3509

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
import Definitions.hex_f8.hex_33.Def_Section5Verified_Section5PhaseRecovery
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery
import Definitions.hex_a9.hex_b3.Def_Section5Verified_Section5QuantizedReconstruction
import Mathlib
import Theorems.hex_53.hex_91.Thm_section5_dyadic_max_score_column
import Theorems.hex_95.hex_a2.Thm_section5_integer_scaled_candidate
import Theorems.hex_9c.hex_7d.Thm_section5_power_column_magnitude_bounds
import Theorems.hex_ce.hex_c3.Thm_section5_scaled_power_output_bounds
section
set_option autoImplicit false

open ContinuousLinearMap InnerProductSpace

/-! Statistical operator error implies the real, sign-ambiguous direction guarantee
used by Theorem 5.6. This is the reconstruction guarantee; no efficient measurement
or classical eigenvector algorithm is assumed to have been constructed here. -/

theorem section5_complexify_norm {n : ℕ} (w : EuclideanSpace ℝ (Fin n)) :
    ‖section5_complexify w‖=‖w‖ := by
  have hs : ‖section5_complexify w‖^2=‖w‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq,section5_complexify,WithLp.ofLp_toLp,
      Complex.norm_real]
  nlinarith [norm_nonneg w,norm_nonneg (section5_complexify w)]



end
set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership Thm49Primitives ContinuousLinearMap InnerProductSpace
theorem solution {n : ℕ} (hn : 1 ≤ n)
    (A : Section5IntegerMatrix n) (q k : ℕ) (hA : IsSelfAdjoint (A.dyadicOperator q))
    (w : EuclideanSpace ℝ (Fin n)) (hw : ‖w‖=1)
    (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ 1/1000)
    (herror : ‖A.dyadicOperator q-rankOne ℂ (section5_complexify w) (section5_complexify w)‖ ≤ η)
    (j : Fin n) (hmax : ∀ i, (A.power (k+1)).columnScore i ≤ (A.power (k+1)).columnScore j) :
    let r := ((2:ℝ)^((q+1)*(k+1)))⁻¹ •
      (WithLp.toLp 2 (fun i => ((A.power (k+1)).realCandidateAt j i:ℝ)))
    1/(3*n*(4:ℝ)^(k+1)) ≤ ‖r‖ ∧ ‖r‖ ≤ 1 := by
  dsimp only
  rw [section5_integer_scaled_candidate]
  obtain ⟨hlo,hhi⟩ := section5_power_column_magnitude_bounds hn (A.dyadicOperator q) hA
    (section5_complexify w) (by rwa [section5_complexify_norm]) η hη hη' herror k j
    (section5_dyadic_max_score_column A q (k+1) j hmax)
  exact section5_scaled_power_output_bounds hn _ (k+1) hlo hhi
