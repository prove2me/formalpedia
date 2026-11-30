-- Prove2me | Theorems.hex_12.hex_c3.Thm_GlobalTheory_CompanionTheory_BZMirabolic_thetaA_eq_of_unip
-- name    : GlobalTheory.CompanionTheory.BZMirabolic.thetaA_eq_of_unip
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:44:10.924077+00:00
-- url     : https://prove2.me/theorems/12c32683-4053-5233-a97c-26d05eb45eb1
-- title:
--   BZMirabolic: theta A eq of unip
-- statement:
--   The BZMirabolic construction uses the theta A eq of unip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaAEqOfUnip.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaAEqOfUnip.lean#L12-L22

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_1f.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaAEqOfUnip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirabolic
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZMirabolic.thetaA_eq_of_unip (ψ : AddChar k Circle) {n : ℕ} (a : Fin n → k) (x : MirUin k n)
    (w : Multiplicative (Fin n → k))
    (hx : ((x : Mir k n) : GL (Fin (n + 1)) k) = unip k n w) :
    thetaA k ψ a x = Circle.toUnits (ψ (a ⬝ᵥ w.toAdd)) := by sorry
