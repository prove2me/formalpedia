-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.factor_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:03:54.33429+00:00
-- url     : https://prove2.me/submissions/645a2a07-8a0a-4d0b-ae59-a0f06eb6f86b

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
import Theorems.hex_84.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx3_G_rpow_neg_mul
import Theorems.hex_3a.hex_c2.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_Xw_pt
import Theorems.hex_3e.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_monL_conj
import Theorems.hex_35.hex_31.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_bounded_sub_base_algebra
import Theorems.hex_14.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_monL_congr
import Theorems.hex_f2.hex_b8.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_monL_map
import Theorems.hex_47.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_Gs_mem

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
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} (hTT : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
include hTT hL
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution (u : Qp P.r P.TT → M.Ty P → ℂ) (hu : ∀ π, (fun q => u q π) ∈ smSub P.r P.TT) (N : ℕ)
    (Y : Fin N → ℝ) (s : ℝ) (ω : Qp P.r P.TT) (i : Iota P N) :
    (((Gq P ω) ^ (-s) : ℝ) : ℂ) *
        Xw P l L (fun q π => ((Gq P q ^ s : ℝ) : ℂ) * u q π) (List.ofFn Y) ω (cast (iota_len P N Y) i) =
      ∑ k, ptMat P (Bm P l L (List.ofFn Y)) ω (cast (iota_len P N Y) i) (cast (iota_len P N Y) k) *
        monL P L u 0 (List.ofFn fun a => Y a + s) ω (cast (iota_len P N fun a => Y a + s) k) := by
  rw [Xw_pt hTT.le hL _ (Gs_mem hTT hL s u hu) (List.ofFn Y) (bounded_sub_base_algebra hTT hL) ω _, Finset.mul_sum]
  rw [← Fintype.sum_equiv (Equiv.cast (iota_len P N Y)) (fun k => _) _ (fun k => rfl)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [monL_conj hTT.le hL u hu s (List.ofFn Y) 0 ω, Equiv.cast_apply, zero_add]
  have e : List.ofFn (fun a => Y a + s) = (List.ofFn Y).map (· + s) := by rw [List.map_ofFn]; rfl
  have hm : Iota P N = Iota P ((List.ofFn Y).map (· + s)).length := by rw [List.length_map, List.length_ofFn]
  have hmh : Iota P ((List.ofFn Y).map (· + s)).length = Iota P (List.ofFn Y).length := by rw [List.length_map]
  rw [monL_congr P L u 0 e (iota_len P N fun a => Y a + s) hm ω k, monL_map P L u 0 s (List.ofFn Y) hmh ω (cast hm k),
    cast_cast, zero_add]
  rw [← mul_assoc, mul_comm _ (ptMat P _ ω _ _), mul_assoc, ← mul_assoc _ (((Gq P ω) ^ s : ℝ) : ℂ),
    G.rpow_neg_mul _ _ (Gq_pos P ω), one_mul]
end Formalism.FourierDecayAlt.P.MAx3.NF
