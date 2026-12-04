-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.G.polynomial_shift_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:35:19.538522+00:00
-- url     : https://prove2.me/submissions/70d13bac-aac6-444f-a8bd-8ce7b8904b8c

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
import Theorems.hex_41.hex_9b.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_smul
import Theorems.hex_94.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_sum
import Theorems.hex_ab.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx3_G_conjS_gL
import Theorems.hex_6c.hex_07.Thm_Formalism_FourierDecayAlt_P_MAx3_G_polyIn_mono
import Theorems.hex_d7.hex_e1.Thm_Formalism_FourierDecayAlt_P_MAx3_G_polyIn_add
import Theorems.hex_19.hex_2f.Thm_Formalism_FourierDecayAlt_P_MAx3_G_polyIn_const_mul
import Theorems.hex_2a.hex_c1.Thm_Formalism_FourierDecayAlt_P_MAx3_G_Ahat_poly
import Theorems.hex_83.hex_63.Thm_Formalism_FourierDecayAlt_P_MAx3_G_raising_operator_polynomial
import Theorems.hex_d8.hex_7d.Thm_Formalism_FourierDecayAlt_P_MAx3_G_polyIn_io
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.G
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.G
theorem _root_.solution {l : ℕ} {L : LevelData (A P (DQ P)) P.r} (hTT : 0 ≤ P.TT) (hL : IsModelLevel P (DQ P) L)
    (w : List ℝ) (X : Qp P.r P.TT → Iota P w.length → ℂ) (hX : ∀ i, (fun q => X q i) ∈ smSub P.r P.TT)
    (Y : ℝ) : LE.PolyS (baseQ P) (gL P l L w Y) X (P.r + 1) := by
  have hA := polyIn_io P (S := Fin w.length) (polyIn_const_mul L.Di (Ahat_poly P L (Y : ℂ)))
  have hR := polyIn_io P (S := Fin w.length) (polyIn_const_mul L.Dbi (raising_operator_polynomial P L (Y : ℂ)))
  have hT := polyIn_add hR (polyIn_mono (polyIn_const_mul ((frW P l L w).ee (Y : ℂ)) hA) (Nat.le_succ P.r))
  have hF := polyIn_mono hA (Nat.le_succ P.r)
  obtain ⟨aT, haT⟩ := hT
  obtain ⟨aF, haF⟩ := hF
  dsimp only at haT haF
  refine ⟨fun k q bi => wordModuleApply P (if bi.1 then aT k else aF k) X q bi.2, fun s (q : Qp P.r P.TT) bi => ?_⟩
  obtain ⟨b, i⟩ := bi
  rw [conjS_gL P hTT hL w Y s X hX q b i]
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [haF, apply_matrix_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [apply_matrix_smul]
  · simp only [if_true]
    rw [haT, apply_matrix_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [apply_matrix_smul]
end Formalism.FourierDecayAlt.P.MAx3.G
