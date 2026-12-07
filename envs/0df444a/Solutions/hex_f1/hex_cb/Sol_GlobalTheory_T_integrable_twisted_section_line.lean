-- Prove2me | solution 1 for GlobalTheory.T.integrable_twisted_section_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:20:21.521901+00:00
-- url     : https://prove2.me/submissions/640f5885-d76f-4924-aeee-8e4725f55fba

import Mathlib
import Definitions.hex_22.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableTwistedSectionLine
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_02.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableTwistedSectionLineStatement
import Theorems.hex_b8.hex_6e.Thm_GlobalTheory_CompanionTheory_WS_inner_integrable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (χ : AddChar F Circle), IsStd χ → ∀ Ψ : F × F → ℂ, GlobalTheory.CompanionTheory.WS.IsSB Ψ → ∀ u : Fˣ, Integrable (fun y : F => Ψ ((u : F), (u : F) * y) * (χ (-y) : ℂ)) (selfDualMeasure χ) := by
  first | exact @GlobalTheory.CompanionTheory.WS.inner_integrable | exact GlobalTheory.CompanionTheory.WS.inner_integrable | (intros; apply GlobalTheory.CompanionTheory.WS.inner_integrable <;> assumption)
end _root_.GlobalTheory.T
