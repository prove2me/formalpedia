-- Prove2me | solution 1 for GlobalTheory.T.jm_theta_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T06:52:21.526731+00:00
-- url     : https://prove2.me/submissions/beeceac9-086d-4cfe-80b6-7f33bfe1ce32

import Mathlib
import Definitions.hex_09.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JmThetaHolds
import Definitions.hex_5d.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_DerivJac
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_5d.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JmThetaHoldsStatement
import Theorems.hex_d9.hex_84.Thm_GlobalTheory_CompanionTheory_JmThetaInv_jmTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
set_option maxHeartbeats 1000000
theorem solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → GlobalTheory.BZSeg.JmTheta k := by
  first | exact @GlobalTheory.CompanionTheory.JmThetaInv.jmTheta | (intros; apply GlobalTheory.CompanionTheory.JmThetaInv.jmTheta <;> all_goals assumption)
