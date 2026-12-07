-- Prove2me | Theorems.hex_14.hex_55.Thm_GlobalTheory_CompanionTheory_WinertLin_Wc_sum
-- name    : GlobalTheory.CompanionTheory.WinertLin.Wc_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:40.843175+00:00
-- url     : https://prove2.me/theorems/14558c7c-3954-58e4-a39e-68179b01d0c2
-- title:
--   Winert Lin: Wc sum
-- statement:
--   The Winert Lin construction uses the Wc sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerSmoothVector.lean#L18-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilWhittakerSmoothVector.lean#L18-L71

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_06.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSmoothVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WinertLin

theorem GlobalTheory.CompanionTheory.WinertLin.Wc_sum : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] [CharZero F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E], Module.finrank F E = 2 → Continuous (algebraMap F E) → ∀ (χ : AddChar F Circle), Continuous χ → ∀ (σ : E ≃ₐ[F] E) (lam : ℂ) (c : Eˣ →* ℂˣ) (n : ℕ) (a : Fin n → ℂ) (Ψ : Fin n → E → ℂ), (∀ j, Continuous (Ψ j)) → (∀ j, HasCompactSupport (Ψ j)) → ∀ g : GL (Fin 2) F, GL2LocalData.Wc χ σ (selfDualMeasure (GL2LocalData.chE E χ)) lam c (fun z => ∑ j, a j * Ψ j z) g = ∑ j, a j * GL2LocalData.Wc χ σ (selfDualMeasure (GL2LocalData.chE E χ)) lam c (Ψ j) g := by sorry
