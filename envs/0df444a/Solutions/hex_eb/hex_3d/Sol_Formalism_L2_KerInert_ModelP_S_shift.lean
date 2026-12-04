-- Prove2me | solution 1 for Formalism.L2.KerInert.ModelP.S_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:35:33.633458+00:00
-- url     : https://prove2.me/submissions/e258a993-4b7a-498b-bfa5-5077697b75eb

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
import Theorems.hex_8a.hex_e3.Thm_Formalism_L2_KerInert_ModelP_S_refl
import Theorems.hex_e1.hex_97.Thm_Formalism_L2_KerInert_ModelP_S_trans
import Theorems.hex_25.hex_bf.Thm_Formalism_L2_KerInert_ModelP_S_add
import Theorems.hex_8d.hex_a4.Thm_Formalism_L2_KerInert_ModelP_S_of_eq
import Theorems.hex_80.hex_16.Thm_Formalism_L2_KerInert_ModelP_simeq_zero_neg
import Theorems.hex_9a.hex_90.Thm_Formalism_L2_KerInert_ModelP_simeq_zero_add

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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ModelP
open NumberField Formalism.BasicNotions Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.L2.Th1.A
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.ModelP
theorem _root_.solution {σ : Type} {x y J K : MvPowerSeries σ ℂ_[p]} (h : Simeq (x + J) (y + K)) (hJ : Simeq J 0)
    (hK : Simeq K 0) : Simeq x y := by
  have a := S_add h (S_refl (-J))
  have b : Simeq (K + -J) 0 := simeq_zero_add hK (simeq_zero_neg hJ)
  have c := S_add (S_refl y) b
  exact S_trans (S_of_eq (by ring)) (S_trans a (S_trans (S_of_eq (by ring)) (S_trans c (S_of_eq (by ring)))))
end Formalism.L2.KerInert.ModelP
