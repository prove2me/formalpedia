-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUThreeC.x_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:50:21.741636+00:00
-- url     : https://prove2.me/submissions/92537bac-8c9a-4704-957d-fd936c9da869

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_f9.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceMapTemperate
import Definitions.hex_3a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionQuotientComplex
import Definitions.hex_da.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionPeriodUnipotentThird
import Theorems.hex_19.hex_40.Thm_GlobalTheory_CompanionTheory_SecFubini_blk_eq
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUThreeC
namespace GlobalTheory.CompanionTheory.PerUThreeC
theorem _root_.solution (h : M22) (x : Fin 2 → ℂ) :
    (Matrix.of.symm (Matrix.of h * blk x) : M23) = ellL h x + cstX h := by
  change _ = Matrix.of.symm (Matrix.of h * GlobalTheory.CompanionTheory.SecFubini.nb x + Matrix.of h * blk 0)
  rw [GlobalTheory.CompanionTheory.SecFubini.blk_eq x, Matrix.mul_add]
end GlobalTheory.CompanionTheory.PerUThreeC
