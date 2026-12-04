-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.eeA_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:21:13.047821+00:00
-- url     : https://prove2.me/submissions/f8aa7c19-74a2-499b-a479-72a7cf9987ec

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
import Theorems.hex_c7.hex_2a.Thm_Formalism_FourierDecayAlt_P_MAx3_G_io_smul
import Theorems.hex_10.hex_f3.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_io_B
import Theorems.hex_ae.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_const
import Theorems.hex_73.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_smul
import Theorems.hex_a1.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_rep_finsum
import Theorems.hex_0c.hex_e7.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_KSS_BA
import Theorems.hex_10.hex_e0.Thm_Formalism_FourierDecayAlt_P_Fr11_io_smul
import Theorems.hex_e9.hex_ca.Thm_Formalism_FourierDecayAlt_P_Fr6_io_smul
import Theorems.hex_82.hex_b4.Thm_Formalism_FourierDecayAlt_P_Fr9_io_smul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_93.hex_6a.Thm_Formalism_FourierDecayAlt_P_Wd2_io_smul
import Theorems.hex_4f.hex_5b.Thm_Formalism_FourierDecayAlt_P_Wd6_io_smul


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} {S : Type} [Fintype S] [DecidableEq S]
variable (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution : Rep L (Gbase P) (fun Y => (io (eeA P (DQ P) Y) : SlopeTestRemainingChoices S (A P (DQ P)))) := by
  obtain ⟨-, -, -, -, -, -, hz, -, -, hzbi, -⟩ := id hL
  have e : ∀ Y, eeA P (DQ P) Y = ∑ j ∈ Finset.Icc 1 (P.k - 1), ∑ π : M.Ty P,
      (Y + (M.rho P π j : ℂ))⁻¹ • (L.ζ * L.ζbi * (kap P (DQ P) (Pi.single π 1) * SS P (DQ P) j)) := by
    intro Y
    show zA P (DQ P) * zbiA P (DQ P) * _ = _
    rw [← hz, ← hzbi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hk : kap P (DQ P) (fun π => (Y + (M.rho P π j : ℂ))⁻¹) =
        ∑ π : M.Ty P, (Y + (M.rho P π j : ℂ))⁻¹ • kap P (DQ P) (Pi.single π 1) := by
      have hf : (fun π => (Y + (M.rho P π j : ℂ))⁻¹) = ∑ π : M.Ty P, (Y + (M.rho P π j : ℂ))⁻¹ • Pi.single π (1 : ℂ) := by
        funext π'
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hf, map_sum]
      exact Finset.sum_congr rfl fun π _ => map_smul _ _ _
    rw [hk, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [smul_mul_assoc, mul_smul_comm]
  have e2 : (fun Y => (io (eeA P (DQ P) Y) : SlopeTestRemainingChoices S (A P (DQ P)))) = fun Y => ∑ j ∈ Finset.Icc 1 (P.k - 1),
      ∑ π ∈ (Finset.univ : Finset (M.Ty P)), (Y + (M.rho P π j : ℂ))⁻¹ •
        (io (L.ζ * L.ζbi * (kap P (DQ P) (Pi.single π 1) * SS P (DQ P) j)) : SlopeTestRemainingChoices S (A P (DQ P))) := by
    funext Y
    rw [e]
    unfold io
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have := G.io_smul P (S := S) (Y + (M.rho P π j : ℂ))⁻¹ (L.ζ * L.ζbi * (kap P (DQ P) (Pi.single π 1) * SS P (DQ P) j))
    unfold io at this
    exact this
  rw [e2]
  refine rep_finsum _ _ fun j hj => rep_finsum _ _ fun π _ => rep_smul _ (fun Y hY => ?_)
    (rep_const (io_B hL hLaw (KSS_BA hL hLaw _ j hj)))
  exact (continuousAt_id.add continuousAt_const).inv₀ (hY j hj π)
end Formalism.FourierDecayAlt.P.MAx3.I4
