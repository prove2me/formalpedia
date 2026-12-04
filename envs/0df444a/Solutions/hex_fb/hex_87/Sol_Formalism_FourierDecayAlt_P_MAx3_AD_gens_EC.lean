-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AD.gens_EC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:10:59.269273+00:00
-- url     : https://prove2.me/submissions/05d3e69e-22e7-48e1-a034-c2b928688feb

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
import Theorems.hex_72.hex_40.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_sc_mem_EC
import Theorems.hex_20.hex_ea.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_alg_mem_EC
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_5c.hex_f0.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_comm
import Theorems.hex_de.hex_1e.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_comm
import Theorems.hex_96.hex_43.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_comm
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
open MeasureTheory ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.AD
theorem _root_.solution (F Fb : (DQ P).R) : L.ζi ∈ EC ((DQ P).fnP F Fb) ∧ L.ζbi ∈ EC ((DQ P).fnP F Fb) ∧
    L.D * L.Dbi ∈ EC ((DQ P).fnP F Fb) ∧ L.Db * L.Di ∈ EC ((DQ P).fnP F Fb) ∧
    (∀ f, kap P (DQ P) f ∈ EC ((DQ P).fnP F Fb)) ∧ ∀ i, L.Drb * L.Dri * SS P (DQ P) i ∈ EC ((DQ P).fnP F Fb) := by
  have fc : ∀ G' Gb : (DQ P).R, (DQ P).fnP G' Gb * (DQ P).fnP F Fb = (DQ P).fnP F Fb * (DQ P).fnP G' Gb :=
    fun G' Gb => Formalism.FourierDecayAlt.P.MAx1.multiplierPair_comm (DQ P) _ _ _ _
  have scm : ∀ G' Gb : (DQ P).R, sc P (DQ P) ((DQ P).fnP G' Gb) ∈ EC ((DQ P).fnP F Fb) := fun G' Gb =>
    sc_mem_EC (fc G' Gb).symm
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, -⟩ := hL
  have lp : ∀ {n : ℕ} (x : Fin n → A P (DQ P)), (∀ i, x i ∈ EC ((DQ P).fnP F Fb)) →
      (List.ofFn x).prod ∈ EC ((DQ P).fnP F Fb) :=
    fun x h => Submonoid.list_prod_mem _ fun y hy => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy; exact h i
  have mDr := lp L.c fun l => by rw [hc]; exact scm _ _
  have mDri := lp L.ci fun l => by rw [hci]; exact scm _ _
  have mDrb := lp L.cb fun l => by rw [hcb]; exact scm _ _
  have mDrbi := lp L.cbi fun l => by rw [hcbi]; exact scm _ _
  have mz : L.ζ ∈ EC ((DQ P).fnP F Fb) := by rw [hz]; exact scm _ _
  have mzi : L.ζi ∈ EC ((DQ P).fnP F Fb) := by rw [hzi]; exact scm _ _
  have mzb : L.ζb ∈ EC ((DQ P).fnP F Fb) := by rw [hzb]; exact scm _ _
  have mzbi : L.ζbi ∈ EC ((DQ P).fnP F Fb) := by rw [hzbi]; exact scm _ _
  have mSS : ∀ i, SS P (DQ P) i ∈ EC ((DQ P).fnP F Fb) := fun i => by
    classical
    exact alg_mem_EC _ _ (fun π' π => if M.Up P i π π' then ((Real.sqrt (M.Nrm P i π) : ℝ) : ℂ) else 0)
      (fun π' π => by simp only [SS, Matrix.of_apply]; split_ifs <;> simp)
  refine ⟨mzi, mzbi, Submonoid.mul_mem _ (Submonoid.mul_mem _ mDr mz) (Submonoid.mul_mem _ mzbi mDrbi),
    Submonoid.mul_mem _ (Submonoid.mul_mem _ mDrb mzb) (Submonoid.mul_mem _ mzi mDri), fun f => ?_,
    fun i => Submonoid.mul_mem _ (Submonoid.mul_mem _ mDrb mDri) (mSS i)⟩
  classical
  exact alg_mem_EC _ _ (fun π π' => if π = π' then f π else 0) fun π π' => by
    have e : kap P (DQ P) f = Matrix.diagonal fun π => algebraMap ℂ (DQ P).Pr (f π) := rfl
    rw [e, Matrix.diagonal_apply]; split_ifs <;> simp
end Formalism.FourierDecayAlt.P.MAx3.AD
