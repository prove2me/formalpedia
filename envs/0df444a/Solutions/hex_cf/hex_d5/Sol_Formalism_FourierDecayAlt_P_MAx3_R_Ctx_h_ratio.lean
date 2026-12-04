-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.Ctx.h_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:23:38.910195+00:00
-- url     : https://prove2.me/submissions/a48c42e5-ba47-4b2b-afd8-75cd555d5f13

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
import Theorems.hex_bc.hex_b2.Thm_Formalism_FourierDecayAlt_P_MAx3_R_qp_split
import Theorems.hex_b2.hex_cf.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_ratio
import Theorems.hex_c2.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx3_R_sides
import Theorems.hex_61.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_sx_pos
import Theorems.hex_22.hex_19.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_qp_pos
import Theorems.hex_4f.hex_d1.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_mid_I
import Theorems.hex_3b.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Ctx_sides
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
variable {P : M.Par} {l : ℕ} {α β Lb : ℝ} {Ntot : ℕ} {w : List ℝ} {Y s : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx3.R
namespace Ctx
theorem _root_.solution (h : Ctx P l α β Lb Ntot w Y s) (π : M.Ty P) (p Z : ℝ)
    (hp : α + (β - α) / 3 ≤ p ∧ p ≤ β - (β - α) / 3) (hZ : α + (β - α) / 3 ≤ Z ∧ Z ≤ β - (β - α) / 3) :
    qp P p / (sx P l π p * sx P l π (p + 1)) ≤ Real.exp 4 * (qp P Z / (sx P l π Z * sx P l π (Z + 1))) := by
  obtain ⟨hf, hg⟩ := h.sides π
  have hT : 0 < P.T * P.T' := mul_pos h.hOK.T_pos h.hOK.T'_pos
  have hform : ∀ X : ℝ, X ∈ Set.Icc α β → qp P X / (sx P l π X * sx P l π (X + 1)) =
      P.T * P.T' * (|ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P π j - 1) X| *
        |ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P π j) X|) := by
    intro X hX
    have hpos : 0 < qp P X / (sx P l π X * sx P l π (X + 1)) := by
      obtain ⟨a, b⟩ := h.sx_pos π X hX
      exact div_pos (h.qp_pos X hX) (mul_pos a b)
    rw [← abs_of_pos hpos]
    simp only [sx, qp_split, ratF, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hT]
    have e1 : I.xpoly P.k (M.rho P π) (X + 1) = ∏ j ∈ Icc 1 (P.k - 1), (X - (-M.rho P π j - 1)) :=
      Finset.prod_congr rfl fun j _ => by ring
    have e2 : I.xpoly P.k (M.rho P π) X = ∏ j ∈ Icc 1 (P.k - 1), (X - -M.rho P π j) :=
      Finset.prod_congr rfl fun j _ => by ring
    have e3 : ∏ i ∈ Icc 1 P.k, (X + (1 / 2 + P.u i)) = ∏ i ∈ Icc 1 P.k, (X - (-(1 / 2) - P.u i)) :=
      Finset.prod_congr rfl fun i _ => by ring
    have e4 : ∏ i ∈ Icc 1 P.k, (X + (1 / 2 + P.u' i)) = ∏ i ∈ Icc 1 P.k, (X - (-(1 / 2) - P.u' i)) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [e1, e2, e3, e4]
    ring
  rw [hform p (h.mid_I p hp), hform Z (h.mid_I Z hZ)]
  have r1 := hf.ratio h.hl1 h.hlk h.hαβ p Z hp hZ
  have r2 := hg.ratio h.hl1 h.hlk h.hαβ p Z hp hZ
  have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  rw [he4]
  calc P.T * P.T' * (|ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P π j - 1) p| *
        |ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P π j) p|)
      ≤ P.T * P.T' * ((Real.exp 2 * |ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i)
          (fun j => -M.rho P π j - 1) Z|) *
          (Real.exp 2 * |ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P π j) Z|)) := by
        gcongr
    _ = _ := by ring
end Ctx
end Formalism.FourierDecayAlt.P.MAx3.R
