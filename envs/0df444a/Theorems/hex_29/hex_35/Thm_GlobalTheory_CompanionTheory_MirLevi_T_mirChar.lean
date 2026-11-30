-- Prove2me | Theorems.hex_29.hex_35.Thm_GlobalTheory_CompanionTheory_MirLevi_T_mirChar
-- name    : GlobalTheory.CompanionTheory.MirLevi.T_mirChar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:39:15.456286+00:00
-- url     : https://prove2.me/theorems/2935e32a-e057-5886-b3c4-b7e874ce8759
-- title:
--   Mir Levi: T mir Char
-- statement:
--   The Mir Levi construction uses the T mir Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiPgRankZeroHolds.lean#L217-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiPgRankZeroHolds.lean#L217-L225

import Mathlib
import Definitions.hex_3a.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvecLeviMulUv
import Definitions.hex_d0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMemTwKerPolyBall
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_bf.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjContinuous
import Definitions.hex_29.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInducedBallIndicatorStatement
import Definitions.hex_f7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantFiniteBallSumStatement
import Definitions.hex_e7.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionBallIndicatorSpanStatement
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirLevi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℂ E]

theorem GlobalTheory.CompanionTheory.MirLevi.T_mirChar (ψ : AddChar k Circle) (N : ℕ) (ρ : Representation ℂ (LH k (N + 1)) E)
    (T : cIndSpace (LH k (N + 1)) ρ →ₗ[ℂ] E)
    (hT1 : ∀ (a : Fin (N + 1) → k) (f), T (cInd (LH k (N + 1)) ρ (uv (N + 1) a) f) = ((ψ (a (Fin.last N)) : Circle) : ℂ) • T f)
    (u : MirUin k (N + 1)) (g : cIndSpace (LH k (N + 1)) ρ) :
    T (cInd (LH k (N + 1)) ρ (u : Mir k (N + 1)) g) = ((mirChar k ψ N u : ℂˣ) : ℂ) • T g := by sorry
