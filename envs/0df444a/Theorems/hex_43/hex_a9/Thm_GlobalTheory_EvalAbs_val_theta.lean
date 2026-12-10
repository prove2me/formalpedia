-- Prove2me | Theorems.hex_43.hex_a9.Thm_GlobalTheory_EvalAbs_val_theta
-- name    : GlobalTheory.EvalAbs.val_theta
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T09:29:20.844321+00:00
-- url     : https://prove2.me/theorems/43a9d4ce-06bc-52fb-9c40-20ddc665f3c1
-- title:
--   Eval Abs: val theta
-- statement:
--   The Eval Abs construction uses the val theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EvaluationFormAbsoluteConvergence.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EvaluationFormAbsoluteConvergence.lean#L88-L91

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_95.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsQuotientIntegrableFoldUnimodular
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingBasePointFourierJacobiGroup
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleMixedModelBaseValueEquivariant
import Definitions.hex_38.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingEvaluationIntegrandContinuousInva
import Definitions.hex_ed.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedBesselJacobiIntegralAbsLe
import Definitions.hex_e5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalUnitarySubgroupCountableDiscreteFundDoma
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomain
import Definitions.hex_41.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilMixedCoordinatesContinuousBoundedSupNorm
import Definitions.hex_4d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctions
import Definitions.hex_c2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContAutRapidDecBoundedIntegrable
import Definitions.hex_d3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiBesselGroupsClosedHaarProduct
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvaluationFormAbsoluteConvergence
import Theorems.hex_ba.hex_03.Thm_GlobalTheory_WeilCube_val_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.EvalAbs
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ} (s : StepBF ψ B J)

theorem GlobalTheory.EvalAbs.val_theta {Ψ : WO B.V J.W → ℂ} (hΨ : IsThetaFunO ψ B.V J.W Ψ) (x : Mx D J.W.rank ρ) :
    IsThetaFunO ψ B.V₀ J.W₀ (val s Ψ x) := by sorry
