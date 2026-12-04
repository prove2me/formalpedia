-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Lift2.meas_perp_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:12:47.528748+00:00
-- url     : https://prove2.me/submissions/56f29558-8820-4243-a8d9-8943ba233c9a

import Definitions.hex_a4.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_AvNonneg
import Definitions.hex_e7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedAbsDetMulIntegralCompMulVecFinitePlace
import Mathlib
import Definitions.hex_b6.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorOpenCompactStatement
import Definitions.hex_8d.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexAnnihilatorsDualityStatement
import Definitions.hex_ec.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeAnnihilatorWithinNhdsStatement
import Definitions.hex_fe.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenCompactLatticeContainingStatement
import Definitions.hex_11.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianDualMeasure_DualMeasure
import Definitions.hex_82.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianDualMeasure_SecondCountableTopologyAndT2Space
import Definitions.hex_19.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalContinuousSectionVecMulOrbitStatement
import Definitions.hex_19.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyHaarDetEqOneNearOneStatement
import Definitions.hex_d6.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureSubgroupRelIndexMulStatement
import Definitions.hex_54.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGLLastBasisVecMulEqStatement
import Definitions.hex_9d.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteImageCompactOpenQuotient
import Definitions.hex_33.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_LatticeIndexLifts_MeasurableSpaceSecondLift
import Theorems.hex_67.hex_ba.Thm_PositivityTheory_RgUd_Form_U_Lift2_perp_compact
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.SplitWeil GlobalTheory.BZMir Filter
open scoped Topology ENNReal NNReal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
attribute [local instance] PositivityTheory.RgUd.Form.U.Lift2.instMeasK
attribute [local instance] PositivityTheory.RgUd.Form.U.Lift2.instBorelK
attribute [local instance] PositivityTheory.RgUd.Form.U.Lift2.instSCK
variable {m : ℕ} (ψ : AddChar k Circle) (ν : Measure (Fin (m + 1) → k)) [ν.IsAddHaarMeasure]
namespace PositivityTheory.RgUd.Form.U.Lift2
theorem _root_.solution (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {A : AddSubgroup (Fin (m + 1) → k)} (h : Lat A) :
    ν (perp ψ A) < ∞ := (perp_compact ψ hψ hψ1 h).measure_lt_top
end PositivityTheory.RgUd.Form.U.Lift2
