-- Prove2me | Theorems.hex_3a.hex_70.Thm_GlobalTheory_CompanionTheory_CenTheta_RealCentral_piRc_central
-- name    : GlobalTheory.CompanionTheory.CenTheta.RealCentral.piRc_central
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:16:44.134554+00:00
-- url     : https://prove2.me/theorems/3a70279b-8cd2-56f3-8cb6-c7cd8a8f950e
-- title:
--   Real Central: pi Rc central
-- statement:
--   The Real Central construction uses the pi Rc central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionCentralCharacter.lean#L109-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilActionCentralCharacter.lean#L109-L166

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_6b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmR
import Definitions.hex_67.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilRepresentationHypothesis
import Definitions.hex_f7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasTemperateGrowthConjPow
import Definitions.hex_07.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionCentralCharacter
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CenTheta GlobalTheory.CompanionTheory.CenTheta.RealCentral

theorem GlobalTheory.CompanionTheory.CenTheta.RealCentral.piRc_central (n : ℤ) (t : ℝ) (a : ℝˣ) (g : GL (Fin 2) ℝ) (x : ℂ) :
    piRc (chC n (Complex.I * t)) (dg2 a a * g) (PhiInf n) x =
      omR n t a * piRc (chC n (Complex.I * t)) g (PhiInf n) x := by sorry
