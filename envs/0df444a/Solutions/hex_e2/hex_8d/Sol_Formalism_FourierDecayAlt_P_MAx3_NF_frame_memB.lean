-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.frame_memB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:01:17.420006+00:00
-- url     : https://prove2.me/submissions/2a379de5-32f6-49ed-8f6c-4b05fb43947c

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
import Theorems.hex_47.hex_e5.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_io_memB
import Theorems.hex_9b.hex_24.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_insert_two_mem_bounded
import Theorems.hex_4e.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_kap_memB
import Theorems.hex_e4.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_zbi_memB
import Theorems.hex_27.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_eeA_memB
import Theorems.hex_a8.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lt
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
variable {S : Type} [Fintype S] [DecidableEq S]
variable {P L} (hL : IsModelLevel P (DQ P) L)
include hL
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution :
    ∀ w : List (Letter ℂ S), (∀ Y, (ofWord L (startM P (DQ P) l) w).ee Y ∈ UB P L S) ∧
      (∀ Y, (ofWord L (startM P (DQ P) l) w).x Y ∈ UB P L S) ∧ (∀ Y, (ofWord L (startM P (DQ P) l) w).xi Y ∈ UB P L S)
  | [] => by
    refine ⟨fun Y => io_memB P L (eeA_memB hL Y), fun Y => io_memB P L (kap_memB P L _),
      fun Y => io_memB P L (kap_memB P L _)⟩
  | lt :: w => by
    obtain ⟨he, hx, hxi⟩ := solution w
    have htz : (tz L : SlopeTestRemainingChoices S (A P (DQ P))) ∈ UB P L S := io_memB P L (Subalgebra.smul_mem _ (zbi_memB P L) _)
    have hDD : ∀ Y Ya, (ofWord L (startM P (DQ P) l) w).DD Y Ya ∈ UB P L S := fun Y Ya =>
      Subalgebra.smul_mem _ (sub_mem (he Y) (he Ya)) _
    have h1 : (1 : SlopeTestRemainingChoices S (A P (DQ P))) ∈ UB P L S := Subalgebra.one_mem _
    have h0 : (0 : SlopeTestRemainingChoices S (A P (DQ P))) ∈ UB P L S := Subalgebra.zero_mem _
    simp only [ofWord]
    split_ifs
    · refine ⟨fun Y => ?_, fun Y => ?_, fun Y => ?_⟩
      · exact insert_two_mem_bounded P L _ _ _ _ _ (add_mem (sub_mem (he Y) (hDD Y _)) htz) (neg_mem (Subalgebra.smul_mem _ h1 _)) h0
          (mul_mem (mul_mem (hxi _) (he Y)) (hx _))
      · exact mul_mem (hx Y) (insert_two_mem_bounded P L _ _ _ _ _ (Subalgebra.smul_mem _ h1 _) h0 h0 h1)
      · exact mul_mem (hxi Y) (insert_two_mem_bounded P L _ _ _ _ _ (Subalgebra.smul_mem _ h1 _) h0 h0 h1)
    · refine ⟨fun Y => ?_, fun Y => ?_, fun Y => ?_⟩
      · exact insert_two_mem_bounded P L _ _ _ _ _ (he Y) h0 (neg_mem (Subalgebra.smul_mem _ (mul_mem (hxi _) (hxi _)) _))
          (add_mem (sub_mem (mul_mem (mul_mem (hxi _) (he Y)) (hx _)) (hDD Y _)) htz)
      · exact mul_mem (hx Y) (insert_two_mem_bounded P L _ _ _ _ _ (Subalgebra.smul_mem _ h1 _) h0 h0 h1)
      · exact mul_mem (hxi Y) (insert_two_mem_bounded P L _ _ _ _ _ (Subalgebra.smul_mem _ h1 _) h0 h0 h1)
end Formalism.FourierDecayAlt.P.MAx3.NF
