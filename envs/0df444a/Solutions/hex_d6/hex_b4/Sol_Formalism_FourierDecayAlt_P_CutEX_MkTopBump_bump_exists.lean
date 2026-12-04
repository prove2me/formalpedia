-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEX.MkTopBump.bump_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:56:39.455954+00:00
-- url     : https://prove2.me/submissions/77e5daff-a3dd-4043-ab5b-54fa0e9d9fbf

import Definitions.hex_ed.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEX2
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_ba.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NegMulCCancel
import Definitions.hex_4f.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReproducingFormulaReduction
import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Definitions.hex_15.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMkTopBump
import Theorems.hex_25.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutEX_MkTopBump_bump_two
import Theorems.hex_5a.hex_e0.Thm_Formalism_FourierDecayAlt_P_CutEX_MkTopBump_rcHaar
import Theorems.hex_8c.hex_02.Thm_Formalism_FourierDecayAlt_P_A6x4_psi_one
import Theorems.hex_94.hex_51.Thm_Formalism_FourierDecayAlt_P_BesselCapelliCommutation_psi_one
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_17.hex_fa.Thm_Formalism_FourierDecayAlt_P_Dx1_SN_psi_one
import Theorems.hex_64.hex_c5.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_psi_cont
import Theorems.hex_8f.hex_12.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_rn_cont
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_99.hex_bf.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_inWb_liftVec
import Theorems.hex_92.hex_cb.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_rn_zero
import Theorems.hex_78.hex_84.Thm_Formalism_FourierDecayAlt_P_MatrixMultiplicationContinuity_psi_cont
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_a0.hex_e9.Thm_Formalism_FourierDecayAlt_P_Qx4_psi_one
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_b1.hex_ad.Thm_Formalism_FourierDecayAlt_P_Qx8_psi_one
import Theorems.hex_a2.hex_cd.Thm_Formalism_QuantumDeterminants_BesselUnipotentEquiv_psi_one
import Theorems.hex_8d.hex_03.Thm_PI_UnitaryGroupMassFormula_QnFFZero_psi_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEX Formalism.FourierDecayAlt.P.CutEX.MkTopBump
attribute [local instance] Formalism.FourierDecayAlt.P.CutEX.MkTopBump.bsS
attribute [local instance] Formalism.FourierDecayAlt.P.CutEX.MkTopBump.bsRC
namespace Formalism.FourierDecayAlt.P.CutEX.MkTopBump
theorem _root_.solution {k p ρ : ℕ} (z z' : Fin (2 * ρ + k + 1) → ℂ) (hz : inWb k ρ z) (hz' : inWb k ρ z') :
    ∃ b : U.RC k p ρ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      (∫ x, (b x : ℂ) * psi k (p + ρ) (liftVec k p ρ z) cStd (U.Rn k p ρ x) ∂(U.muRC k p ρ)) ≠ 0 ∧
      (∫ x, (b x : ℂ) * star (psi k (p + ρ) (liftVec k p ρ z') cStd (U.Rn k p ρ x)) ∂(U.muRC k p ρ)) ≠ 0 := by
  have hc : Continuous (fun x : U.RC k p ρ => psi k (p + ρ) (liftVec k p ρ z) cStd (U.Rn k p ρ x)) :=
    (Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity.psi_cont _ _).comp (Formalism.FourierDecayAlt.P.Dx2.SplitF.rn_cont p ρ)
  have hc' : Continuous (fun x : U.RC k p ρ => star (psi k (p + ρ) (liftVec k p ρ z') cStd (U.Rn k p ρ x))) :=
    ((Formalism.FourierDecayAlt.P.MatrixMultiplicationContinuity.psi_cont _ _).comp (Formalism.FourierDecayAlt.P.Dx2.SplitF.rn_cont p ρ)).star
  have h0 : psi k (p + ρ) (liftVec k p ρ z) cStd (U.Rn k p ρ 0) = 1 := by
    rw [Formalism.FourierDecayAlt.P.LeftFubiniLemmas.rn_zero]
    exact Formalism.FourierDecayAlt.P.Qx5.psi_one (Formalism.FourierDecayAlt.P.LeftFubiniLemmas.inWb_liftVec hz) _
  have h0' : star (psi k (p + ρ) (liftVec k p ρ z') cStd (U.Rn k p ρ 0)) = 1 := by
    rw [Formalism.FourierDecayAlt.P.LeftFubiniLemmas.rn_zero, Formalism.FourierDecayAlt.P.Qx5.psi_one (Formalism.FourierDecayAlt.P.LeftFubiniLemmas.inWb_liftVec hz') _, star_one]
  have := @rcHaar k p ρ
  unfold U.muRC
  exact bump_two volume _ _ hc hc' h0 h0'
end Formalism.FourierDecayAlt.P.CutEX.MkTopBump
