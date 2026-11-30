-- Prove2me | Theorems.hex_30.hex_fc.Thm_GlobalTheory_CompanionTheory_MirFourier_FiniteInversion_chi_eq_one
-- name    : GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.chi_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:43:04.956368+00:00
-- url     : https://prove2.me/theorems/30fcdaf6-aff6-56a0-b769-6c175c56076b
-- title:
--   Finite Inversion: chi eq one
-- statement:
--   The Finite Inversion construction uses the chi eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedKernelOfSmallBoxCharacter.lean#L81-L85

import Mathlib
import Definitions.hex_53.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipMir
import Definitions.hex_de.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelOfSmallBoxCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BZMir GroundTheory.LocalField Matrix GlobalTheory.CompanionTheory.MirFourier
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.MirFourier.FiniteInversion
open GlobalTheory.CompanionTheory.TwistedAverage
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {ψ : AddChar k Circle}

theorem GlobalTheory.CompanionTheory.MirFourier.FiniteInversion.chi_eq_one (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {n : ℕ} {a : Fin n → k}
    {x : Multiplicative (Fin n → k)} (h : a ⬝ᵥ x.toAdd ∈ valBall k (addCharConductor ψ)) :
    chi k ψ a x = 1 := by sorry
