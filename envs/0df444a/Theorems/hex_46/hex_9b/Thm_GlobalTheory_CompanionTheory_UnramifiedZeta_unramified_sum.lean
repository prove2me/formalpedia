-- Prove2me | Theorems.hex_46.hex_9b.Thm_GlobalTheory_CompanionTheory_UnramifiedZeta_unramified_sum
-- name    : GlobalTheory.CompanionTheory.UnramifiedZeta.unramified_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:28:12.358569+00:00
-- url     : https://prove2.me/theorems/469b5afc-9b80-5c40-bc44-ba62ec3a05b8
-- title:
--   Unramified Zeta: unramified sum
-- statement:
--   The Unramified Zeta construction uses the unramified sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCpowLtOne.lean#L41-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormCpowLtOne.lean#L41-L82

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_31.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurInverseEqReversedNegStatement
import Definitions.hex_21.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL3DiagStatement
import Definitions.hex_3f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL3LongWeylDualStatement
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL2DiagStatement
import Definitions.hex_fb.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShintaniFormulaGL2LongWeylDualStatement
import Definitions.hex_11.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CauchyIdentitySchurGL3GL2Statement
import Definitions.hex_1c.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedRankinSelbergEqLFactorStatement
import Definitions.hex_3f.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCpowLtOne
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramifiedZeta

theorem GlobalTheory.CompanionTheory.UnramifiedZeta.unramified_sum : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle), IsStd ψ → ∀ ν : Fˣ →* ℂˣ, IsUnit1 ν → IsUnramifiedChar ν → ∀ y : Fin 2 → ℂˣ, (∀ j, ‖((y j : ℂˣ) : ℂ)‖ = 1) → ∀ W' : GL (Fin 2) F → ℂ, (∀ g, W' g = Spherical.sphericalWhittaker (Circle.coeHom.compAddChar ψ⁻¹) y g) → ∀ s : ℂ, 0 < s.re → zU (sphW ψ ν) W' s = ∏ i : Fin 3, ∏ j : Fin 2, (1 - ((![ν (unifUnit F), 1, (ν (unifUnit F))⁻¹] : Fin 3 → ℂˣ) i : ℂ) * ((y j : ℂˣ) : ℂ) * (residueCard F : ℂ) ^ (-s))⁻¹ ∧ zU (GL2LocalData.dW3 (sphW ψ ν)) (GL2LocalData.dW2 W') s = ∏ i : Fin 3, ∏ j : Fin 2, (1 - ((![ν (unifUnit F), 1, (ν (unifUnit F))⁻¹] : Fin 3 → ℂˣ) i : ℂ) * (((y j)⁻¹ : ℂˣ) : ℂ) * (residueCard F : ℂ) ^ (-s))⁻¹ := by sorry
