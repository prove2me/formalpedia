-- Prove2me | solution 1 for GlobalTheory.T.measurable_local_theta_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:16:07.422401+00:00
-- url     : https://prove2.me/submissions/581d8bc1-e811-4061-a6d4-6f3c84c26256

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableLocalThetaCoefficient
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_c4.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableLocalThetaCoefficientStatement
import Theorems.hex_86.hex_25.Thm_GlobalTheory_CompanionTheory_FexThetaMeas_measurable_fL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (c : HeckeCharacter K) (v : Pl) (L : LM c v),
  L.ok → ∀ (g : GL (Fin 2) (Qv v)) (ξ : K), Measurable (fL L g ξ) := by
  first | exact @GlobalTheory.CompanionTheory.FexThetaMeas.measurable_fL | exact GlobalTheory.CompanionTheory.FexThetaMeas.measurable_fL | (intros; apply GlobalTheory.CompanionTheory.FexThetaMeas.measurable_fL <;> assumption)
end _root_.GlobalTheory.T
