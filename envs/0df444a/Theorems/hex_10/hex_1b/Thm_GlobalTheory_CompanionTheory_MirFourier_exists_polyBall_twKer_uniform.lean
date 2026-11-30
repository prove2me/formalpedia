-- Prove2me | Theorems.hex_10.hex_1b.Thm_GlobalTheory_CompanionTheory_MirFourier_exists_polyBall_twKer_uniform
-- name    : GlobalTheory.CompanionTheory.MirFourier.exists_polyBall_twKer_uniform
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:02:44.127921+00:00
-- url     : https://prove2.me/theorems/101b53fc-1a4b-5abb-8042-fce9aeecdefa
-- title:
--   Mir Fourier: exists poly Ball tw Ker uniform
-- statement:
--   The Mir Fourier construction uses the exists poly Ball tw Ker uniform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwKerPolyBallLeOfValuationLe.lean#L126-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwKerPolyBallLeOfValuationLe.lean#L126-L148

import Mathlib
import Definitions.hex_c1.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolyBall
import Definitions.hex_89.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwKerIffAverage
import Definitions.hex_7b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierTransformInversionLocalFieldPi
import Definitions.hex_03.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwKerPolyBallLeOfValuationLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier ValuativeRel
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirFourier

theorem GlobalTheory.CompanionTheory.MirFourier.exists_polyBall_twKer_uniform : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle), Continuous ψ →
    ∀ {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (Multiplicative (Fin n → k)) V) (v : V) (t : kˣ),
    (∀ a : Fin n → k, ∃ s : kˣ, v ∈ twKer ρ (polyBall n s) (resChr ψ a (polyBall n s))) →
    ∃ s : kˣ, ∀ a : Fin n → k, Multiplicative.ofAdd a ∈ polyBall n t →
      v ∈ twKer ρ (polyBall n s) (resChr ψ a (polyBall n s)) := by sorry
