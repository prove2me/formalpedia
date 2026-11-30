-- Prove2me | Theorems.hex_31.hex_df.Thm_GlobalTheory_CompanionTheory_MirLevi_core
-- name    : GlobalTheory.CompanionTheory.MirLevi.core
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:48:02.245138+00:00
-- url     : https://prove2.me/theorems/31df947a-461b-412a-bd0f-29cda30a3616
-- title:
--   Mir Levi: core
-- statement:
--   The Mir Levi construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiPgRankZeroHolds.lean#L441-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiPgRankZeroHolds.lean#L441-L448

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
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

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
open GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.SmGL
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.MirLevi.core (ψ : AddChar k Circle) (hψ : Continuous ψ) (N : ℕ) (H : Subgroup (Mir k (N + 1))) (hH : H = LH k (N + 1))
    (ρ : Representation ℂ H E) (hρ : IsSmooth ρ)
    (hlv : ∀ m : Mir k N, levi k (N + 1) (m : GL (Fin (N + 1)) k) ∈ H)
    (ρ' : Representation ℂ (Mir k N) E)
    (hρ' : ∀ (m : Mir k N) (x : E), ρ' m x = ((nabs k (Matrix.GeneralLinearGroup.det (m : GL (Fin (N + 1)) k)) : ℝ) : ℂ) • ρ ⟨_, hlv m⟩ x) :
    Nonempty ((phiMinus k ψ (cInd H ρ)).Equiv ρ') := by sorry
