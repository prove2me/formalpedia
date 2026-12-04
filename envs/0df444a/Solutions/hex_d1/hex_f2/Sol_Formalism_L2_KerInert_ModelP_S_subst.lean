-- Prove2me | solution 1 for Formalism.L2.KerInert.ModelP.S_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:31:28.212244+00:00
-- url     : https://prove2.me/submissions/8a4bbf15-b982-4e0b-bbac-931424f21585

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
import Theorems.hex_da.hex_2c.Thm_Formalism_L2_KerInert_ModelP_S_iff
import Theorems.hex_cf.hex_53.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_simeqRules
import Theorems.hex_ac.hex_57.Thm_Formalism_InvariantFactorPaths_G7_Top_simeqRules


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
theorem _root_.solution {σ κ : Type} [Finite σ] (s : σ → MvPowerSeries κ ℂ_[p])
    (hs0 : ∀ i, MvPowerSeries.constantCoeff (s i) = 0) (hsI : ∀ i, IntegralMv (s i))
    {f g : MvPowerSeries σ ℂ_[p]} (h : Simeq f g) : Simeq (MvPowerSeries.subst s f) (MvPowerSeries.subst s g) :=
  (S_iff _ _).2 ((Formalism.InvariantFactorPaths.G7.Top.simeqRules ℂ_[p] σ).2.2.2.2 κ f g s hs0 (fun i n => hsI i n) ((S_iff _ _).1 h))
end Formalism.L2.KerInert.ModelP
