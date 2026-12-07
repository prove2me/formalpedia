-- Prove2me | solution 1 for GlobalTheory.T.integrable_split_whittaker_density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:59:07.787487+00:00
-- url     : https://prove2.me/submissions/ce76def8-5e68-4ee2-82fb-aaa0bcd24a47

import Mathlib
import Definitions.hex_34.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSplitWhittakerDensity
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_14.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSplitWhittakerDensityStatement
import Theorems.hex_79.hex_7a.Thm_GlobalTheory_CompanionTheory_WS_integrable_den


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (χ : AddChar F Circle), IsStd χ → ∀ c₁ c₂ : Fˣ →* ℂˣ, IsUnit1 c₁ → IsUnit1 c₂ → ∀ Ψ : F × F → ℂ, GlobalTheory.CompanionTheory.WS.IsSB Ψ → Integrable (GlobalTheory.CompanionTheory.WS.den χ c₁ c₂ Ψ) (multHaar F) := by
  first | exact @GlobalTheory.CompanionTheory.WS.integrable_den | exact GlobalTheory.CompanionTheory.WS.integrable_den | (intros; apply GlobalTheory.CompanionTheory.WS.integrable_den <;> assumption)
end _root_.GlobalTheory.T
