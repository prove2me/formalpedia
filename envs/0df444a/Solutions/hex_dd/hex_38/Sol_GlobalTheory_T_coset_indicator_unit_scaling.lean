-- Prove2me | solution 1 for GlobalTheory.T.coset_indicator_unit_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:09.562934+00:00
-- url     : https://prove2.me/submissions/74082727-ebc4-4d9f-b6ae-9f06c829cdd3

import Mathlib
import Definitions.hex_29.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetIndicatorUnitScaling
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_b0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetIndicatorUnitScalingStatement
import Theorems.hex_8c.hex_d1.Thm_GlobalTheory_CompanionTheory_WS_cosetInd_unit_smul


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (n : ℤ) (x : F × F) (t : Fˣ), t ∈ unitFiltrationUnits F 0 → GlobalTheory.CompanionTheory.WS.cosetInd n ((t : F) • x) = fun v => GlobalTheory.CompanionTheory.WS.cosetInd n x (((t⁻¹ : Fˣ) : F) • v) := by
  first | exact @GlobalTheory.CompanionTheory.WS.cosetInd_unit_smul | exact GlobalTheory.CompanionTheory.WS.cosetInd_unit_smul | (intros; apply GlobalTheory.CompanionTheory.WS.cosetInd_unit_smul <;> assumption)
end _root_.GlobalTheory.T
