-- Prove2me | solution 2 for Formalism.L2.KerInert.MC.intPS_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T11:58:37.564789+00:00
-- url     : https://prove2.me/submissions/527fcac0-b2c0-4fc0-b8d1-0c19ff5bdb42

import Mathlib
import Definitions.hex_d6.hex_2d.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementModel
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_2a.hex_6e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveEndoAll
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_b3.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalGroupCommon_ExpLog
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneWittExistsOf
import Theorems.hex_0f.hex_29.Thm_Formalism_L2_KerInert_MC_den_cc
import Theorems.hex_00.hex_64.Thm_Formalism_L2_KerInert_MC_den_mul_vv
import Theorems.hex_00.hex_35.Thm_P2M_Formalism_L2_KerInert_MC_intPS_C__44b7845323e1
import Theorems.hex_ce.hex_cc.Thm_P2M_Formalism_L2_KerInert_MC_intPS_X__ef16191853cd
import Theorems.hex_e9.hex_b4.Thm_P2M_Formalism_L2_KerInert_MC_intPS_add__dfff333be605
import Theorems.hex_0d.hex_43.Thm_P2M_Formalism_L2_KerInert_MC_intPS_sub__d6df5ff4a327
import Theorems.hex_f8.hex_2f.Thm_P2M_Formalism_L2_KerInert_MC_intPS_mul__0e35750dc56c
import Theorems.hex_5a.hex_4c.Thm_Formalism_L2_KerInert_MC_intPS_wSer
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_f4.hex_9b.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_intMv_of_mul_eq_one
import Theorems.hex_a8.hex_96.Thm_Formalism_L2_Th1_C_Pts_intMv_of_intPS
import Theorems.hex_66.hex_64.Thm_Formalism_L2_Th1_C_Pts_intPS_of_intMv
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MC
open Formalism.L2.Th1.A
open Formalism.L2.Th1.C
variable {K : Type} [Field K] [CharZero K] (R' : Subring K)
variable {R'}
namespace Formalism.L2.KerInert.MC
theorem _root_.solution (W : WeierstrassCurve K) (hW : CoeffIn R' W) (C : WeierstrassCurve.VariableChange K)
    (hu : ((C.u : Kˣ) : K) ∈ R') (hr : C.r ∈ R') (hs : C.s ∈ R') (ht : C.t ∈ R') : IntPS R' (phi W C) := by
  have hw := intPS_wSer R' hW
  have hden : IntPS R' (den W C) :=
    intPS_add' R' (intPS_add' R' (intPS_C' R' R'.one_mem) (intPS_mul' R' (intPS_C' R' hs) (intPS_X' R')))
      (intPS_mul' R' (intPS_C' R' (R'.sub_mem ht (R'.mul_mem hs hr))) hw)
  have hv : IntPS R' (vv W C) :=
    Pts.intPS_of_intMv (IntegralMvPolynomialLemmas.intMv_of_mul_eq_one (Pts.intMv_of_intPS hden) (den_cc W C) (den_mul_vv W C))
  exact intPS_mul' R' (intPS_mul' R' (intPS_C' R' hu) (intPS_sub' R' (intPS_X' R') (intPS_mul' R' (intPS_C' R' hr) hw))) hv
end Formalism.L2.KerInert.MC
