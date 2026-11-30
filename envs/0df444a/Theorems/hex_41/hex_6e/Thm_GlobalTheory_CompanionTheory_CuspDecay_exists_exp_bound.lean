-- Prove2me | Theorems.hex_41.hex_6e.Thm_GlobalTheory_CompanionTheory_CuspDecay_exists_exp_bound
-- name    : GlobalTheory.CompanionTheory.CuspDecay.exists_exp_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:21:41.651173+00:00
-- url     : https://prove2.me/theorems/416e9232-0137-40ea-b54d-1f32db3dd9be
-- title:
--   Cusp Decay: exists exp bound
-- statement:
--   The Cusp Decay construction uses the exists exp bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBoundOfIsBigO.lean#L29-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsBoundOfIsBigO.lean#L29-L69

import Mathlib
import Definitions.hex_76.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBoundOfIsBigO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex Filter Asymptotics CongruenceSubgroup ModularFormClass
open scoped Real MatrixGroups Modular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspDecay

theorem GlobalTheory.CompanionTheory.CuspDecay.exists_exp_bound {f : ℍ → ℂ} {e C : ℝ}
    (hO : f =O[atImInfty] fun τ ↦ Real.exp (-2 * π * τ.im))
    (hC : ∀ τ : ℍ, ‖f τ‖ ≤ C / τ.im ^ e) :
    ∃ D : ℝ, ∀ τ : ℍ, 1 ≤ τ.im → ‖f τ‖ ≤ D * Real.exp (-τ.im) := by sorry
