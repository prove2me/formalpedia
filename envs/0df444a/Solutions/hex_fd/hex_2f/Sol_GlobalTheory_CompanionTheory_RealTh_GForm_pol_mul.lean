-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealTh.GForm.pol_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:04:40.736022+00:00
-- url     : https://prove2.me/submissions/682494e7-0b9e-4244-b1cf-b5c811192cf5

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
import Definitions.hex_38.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaKernelFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTh GlobalTheory.CompanionTheory.RealTh.GForm
namespace GlobalTheory.CompanionTheory.RealTh.GForm
theorem _root_.solution (n : ℤ) (x y : ℂ) : pol n (x * y) = pol n x * pol n y := by
  unfold pol
  split_ifs
  · rw [map_mul, mul_pow]
  · rw [mul_pow]
end GlobalTheory.CompanionTheory.RealTh.GForm
