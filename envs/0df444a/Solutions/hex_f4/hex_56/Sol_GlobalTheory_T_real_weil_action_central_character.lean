-- Prove2me | solution 1 for GlobalTheory.T.real_weil_action_central_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:16:13.100275+00:00
-- url     : https://prove2.me/submissions/4e50a069-8651-4fe3-8de9-3e90d48aca18

import Mathlib
import Definitions.hex_07.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionCentralCharacter
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_f9.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionCentralCharacterStatement
import Theorems.hex_3a.hex_70.Thm_GlobalTheory_CompanionTheory_CenTheta_RealCentral_piRc_central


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
open GlobalTheory.CompanionTheory.CenTheta
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℤ) (t : ℝ) (a : ℝˣ) (g : GL (Fin 2) ℝ) (x : ℂ), piRc (chC n (Complex.I * t)) (dg2 a a * g) (PhiInf n) x = omR n t a * piRc (chC n (Complex.I * t)) g (PhiInf n) x := by
  first | exact @GlobalTheory.CompanionTheory.CenTheta.RealCentral.piRc_central | exact GlobalTheory.CompanionTheory.CenTheta.RealCentral.piRc_central | (intros; apply GlobalTheory.CompanionTheory.CenTheta.RealCentral.piRc_central <;> assumption)
end _root_.GlobalTheory.T
