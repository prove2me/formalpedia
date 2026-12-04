-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.K.bRvPQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:46:27.121128+00:00
-- url     : https://prove2.me/submissions/a9734137-24e0-4bee-b8fc-de9a32056602

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_66.hex_6f.Thm_Formalism_FourierDecayAlt_P_MAx3_K_raising_variant_D_inv_pow
import Theorems.hex_f6.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx3_K_raising_variant_D_bar_inv_pow
import Theorems.hex_5b.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx3_K_drv_comm_P
import Theorems.hex_5e.hex_89.Thm_Formalism_FourierDecayAlt_P_MAx3_K_drv_comm_Q
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ} {L : LevelData A r} {S : Submonoid A} {Hs : Set A}
namespace Formalism.FourierDecayAlt.P.MAx3.K
theorem _root_.solution (b : A) (y : ℂ) (i i' : ℕ) (H : List A) : ∃ cs : List (ℂ × ℂ),
    b * L.R0v y * (L.Di ^ i * L.Dbi ^ i') * H.prod = tm L b i i' (L.R0v (y + i') :: H) +
      (cs.map fun x => x.1 • tm L (b * (L.Dr * L.Dbi)) i i' (L.Ahatv x.2 :: H)).sum := by
  obtain ⟨cs, hcs⟩ := raising_variant_D_bar_inv_pow L i' y
  refine ⟨cs, ?_⟩
  have e1 : b * L.R0v y * (L.Di ^ i * L.Dbi ^ i') * H.prod =
      b * L.Di ^ i * (L.Dbi ^ i' * (L.R0v (y + i') + (cs.map fun x => x.1 • (L.Dr * L.Dbi * L.Ahatv x.2)).sum)) *
        H.prod := by
    rw [← hcs, mul_assoc b (L.R0v y), ← mul_assoc (L.R0v y), raising_variant_D_inv_pow]; simp only [mul_assoc]
  rw [e1, mul_add, mul_add, add_mul]
  congr 1
  · unfold tm; rw [List.prod_cons]; simp only [mul_assoc]
  · rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc]
    congr 1
    have tQ : ∀ z, L.Dbi ^ i' * (L.Dr * (L.Dbi * z)) = L.Dr * (L.Dbi * (L.Dbi ^ i' * z)) := fun z => by
      rw [← mul_assoc L.Dr, ← mul_assoc, ← drv_comm_Q, mul_assoc, mul_assoc]
    have tP : ∀ z, L.Di ^ i * (L.Dr * (L.Dbi * z)) = L.Dr * (L.Dbi * (L.Di ^ i * z)) := fun z => by
      rw [← mul_assoc L.Dr, ← mul_assoc, ← drv_comm_P, mul_assoc, mul_assoc]
    unfold tm; rw [List.prod_cons]; simp only [mul_assoc]
    rw [tQ, tP]
end Formalism.FourierDecayAlt.P.MAx3.K
