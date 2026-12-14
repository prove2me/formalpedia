-- Prove2me | solution 2 for P2M_GlobalTheory_CompanionTheory_PerUC_measurable_chC__9679f655881c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:45.760106+00:00
-- url     : https://prove2.me/submissions/b3521321-fee0-4fd2-9577-6a6ec001e68d

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_2d.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitPowDecayLeStatement
import Definitions.hex_2f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableWhittakerInnerQuotientInvStatement
import Definitions.hex_c5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantTorusLtTopStatement
import Definitions.hex_8d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeConstMulTorusStatement
import Definitions.hex_44.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionPeriodUnipotentSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC
theorem solution (n : ℤ) (s : ℂ) : Measurable (chC n s) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold chC; first | fun_prop | continuity | measurability | simp_all | aesop)
